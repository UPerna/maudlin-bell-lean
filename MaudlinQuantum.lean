import Mathlib

set_option warningAsError true

/-!
# Quantum arguments from Maudlin's Bell lecture

The file models the displayed experiments using exact arithmetic. See the
README for the source passages and the scope of each theorem.
-/

open scoped BigOperators Matrix

namespace MaudlinQuantum

section OneQubit

abbrev Qubit := Fin 2 → ℂ
abbrev Observable := Matrix (Fin 2) (Fin 2) ℂ

def pauliX : Observable := !![0, 1; 1, 0]
def pauliY : Observable := !![0, -Complex.I; Complex.I, 0]
def pauliZ : Observable := !![1, 0; 0, -1]

theorem pauliX_sq : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliX, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem pauliY_sq : pauliY * pauliY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliY, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Complex.I_mul_I]

theorem pauliXY_anticommute : pauliY * pauliX = -(pauliX * pauliY) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliX, pauliY, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliSum_sq : (pauliX + pauliY) * (pauliX + pauliY) = (2 : ℂ) • (1 : Observable) := by
  calc
    _ = pauliX * pauliX + pauliY * pauliY + (pauliX * pauliY + pauliY * pauliX) := by
      noncomm_ring
    _ = _ := by
      rw [pauliX_sq, pauliY_sq, pauliXY_anticommute, add_neg_cancel, add_zero, two_smul]

/-- A possible definite reading is a real eigenvalue with a nonzero eigenvector. -/
def HasOutcome (A : Observable) (r : ℝ) : Prop :=
  ∃ ψ : Qubit, ψ ≠ 0 ∧ A *ᵥ ψ = (r : ℂ) • ψ

theorem outcome_sq {A : Observable} {k r : ℝ}
    (square : A * A = (k : ℂ) • (1 : Observable)) (outcome : HasOutcome A r) :
    r ^ 2 = k := by
  obtain ⟨ψ, hψ, h⟩ := outcome
  have doubled : (A * A) *ᵥ ψ = ((r : ℂ) * (r : ℂ)) • ψ := by
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, h, smul_smul]
  rw [square, Matrix.smul_mulVec, Matrix.one_mulVec] at doubled
  have nonzeroCoordinate : ∃ i, ψ i ≠ 0 := by
    by_contra! hzero
    apply hψ
    funext i
    exact hzero i
  obtain ⟨i, hi⟩ := nonzeroCoordinate
  have coordinate : (k : ℂ) * ψ i = ((r : ℂ) * (r : ℂ)) * ψ i := congrFun doubled i
  have scalar := mul_right_cancel₀ hi coordinate
  rw [pow_two]
  exact_mod_cast scalar.symm

private theorem eq_sign_of_sq_eq_one {r : ℝ} (hr : r ^ 2 = 1) : r = 1 ∨ r = -1 := by
  have h : (r - 1) * (r + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp h with h | h
  · left
    linarith
  · right
    linarith

/-- Bell's counterexample to pointwise additivity for incompatible observables. -/
theorem no_additive_pauli_outcomes {x y sum : ℝ}
    (hx : HasOutcome pauliX x) (hy : HasOutcome pauliY y)
    (hs : HasOutcome (pauliX + pauliY) sum) : sum ≠ x + y := by
  intro hadd
  have hxSq : x ^ 2 = 1 := outcome_sq (by simpa using pauliX_sq) hx
  have hySq : y ^ 2 = 1 := outcome_sq (by simpa using pauliY_sq) hy
  have hsSq : (x + y) ^ 2 = 2 := by
    rw [← hadd]
    exact outcome_sq (by simpa using pauliSum_sq) hs
  rcases eq_sign_of_sq_eq_one hxSq with rfl | rfl <;>
    rcases eq_sign_of_sq_eq_one hySq with rfl | rfl <;> norm_num at hsSq

theorem pauliX_hermitian : pauliX.IsHermitian := by
  change pauliXᴴ = pauliX
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliX, Matrix.conjTranspose_apply]

theorem pauliY_hermitian : pauliY.IsHermitian := by
  change pauliYᴴ = pauliY
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliY, Matrix.conjTranspose_apply]

/-- The three-observable obstruction applies to valuations on all Hermitian qubit matrices. -/
theorem no_additive_qubit_valuation (value : Observable → ℝ)
    (chooseOutcome : ∀ A, A.IsHermitian → HasOutcome A (value A)) :
    ¬ ∀ A B, A.IsHermitian → B.IsHermitian → value (A + B) = value A + value B := by
  intro additive
  exact no_additive_pauli_outcomes (chooseOutcome pauliX pauliX_hermitian)
    (chooseOutcome pauliY pauliY_hermitian)
    (chooseOutcome (pauliX + pauliY) (pauliX_hermitian.add pauliY_hermitian))
    (additive pauliX pauliY pauliX_hermitian pauliY_hermitian)

/-- The state-dependent trace expectation obeys additivity for all matrices. -/
theorem trace_expectation_add (ρ A B : Observable) :
    Matrix.trace (ρ * (A + B)) = Matrix.trace (ρ * A) + Matrix.trace (ρ * B) := by
  rw [mul_add, Matrix.trace_add]

/-- The positive-Z preparation gives equal probabilities for the two X readings. -/
theorem transverse_spin_unbiased :
    let ρ := (1 / 2 : ℂ) • (1 + pauliZ)
    let pos := (1 / 2 : ℂ) • (1 + pauliX)
    let neg := (1 / 2 : ℂ) • (1 - pauliX)
    Matrix.trace (ρ * pos) = (1 / 2 : ℂ) ∧ Matrix.trace (ρ * neg) = (1 / 2 : ℂ) := by
  constructor <;> norm_num [pauliX, pauliZ, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.one_apply]

end OneQubit

section Singlet

abbrev PlaneMatrix := Matrix (Fin 2) (Fin 2) ℝ
abbrev PairIndex := Fin 2 × Fin 2

def planarSpin (x z : ℝ) : PlaneMatrix := !![z, x; x, -z]

noncomputable def spinAt (θ : ℝ) : PlaneMatrix := planarSpin (Real.sin θ) (Real.cos θ)

theorem spinAt_sq (θ : ℝ) : spinAt θ * spinAt θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spinAt, planarSpin, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Unnormalized vector for the singlet, with squared norm two. -/
def singletRaw (ij : PairIndex) : ℝ :=
  if ij = (0, 1) then 1 else if ij = (1, 0) then -1 else 0

theorem singletRaw_norm_sq : singletRaw ⬝ᵥ singletRaw = 2 := by
  norm_num [dotProduct, singletRaw, Fintype.sum_prod_type, Fin.sum_univ_two]

noncomputable def singletExpectation (A : Matrix PairIndex PairIndex ℝ) : ℝ :=
  (singletRaw ⬝ᵥ (A *ᵥ singletRaw)) / 2

theorem singlet_planar_correlation (x z x' z' : ℝ) :
    singletExpectation (Matrix.kronecker (planarSpin x z) (planarSpin x' z')) =
      -(x * x' + z * z') := by
  norm_num [singletExpectation, singletRaw, Matrix.mulVec, dotProduct, Matrix.kronecker,
    Matrix.kroneckerMap, planarSpin, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Opposite readings are the negative parity of two ±1 outcomes. -/
noncomputable def singletDisagreement (a b : ℝ) : ℝ :=
  (1 - singletExpectation (Matrix.kronecker (spinAt a) (spinAt b))) / 2

theorem singlet_disagreement_formula (a b : ℝ) :
    singletDisagreement a b = Real.cos ((a - b) / 2) ^ 2 := by
  rw [singletDisagreement, spinAt, spinAt, singlet_planar_correlation]
  have h := Real.cos_two_mul ((a - b) / 2)
  rw [show 2 * ((a - b) / 2) = a - b by ring, Real.cos_sub] at h
  linarith

theorem singlet_aligned (a : ℝ) : singletDisagreement a a = 1 := by
  rw [singlet_disagreement_formula]
  simp

noncomputable def lectureAngle (i : Fin 3) : ℝ := (i.val : ℝ) * (Real.pi / 3)

/-- The 0°, 60°, 120° chart in the lecture. -/
theorem lecture_angles :
    singletDisagreement (lectureAngle 0) (lectureAngle 1) = 3 / 4 ∧
    singletDisagreement (lectureAngle 1) (lectureAngle 2) = 3 / 4 ∧
    singletDisagreement (lectureAngle 0) (lectureAngle 2) = 1 / 4 := by
  simp only [singlet_disagreement_formula, lectureAngle, Fin.isValue, Fin.val_zero,
    Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  have h6 : Real.cos (Real.pi / 6) ^ 2 = (3 / 4 : ℝ) := by
    rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have h3 : Real.cos (Real.pi / 3) ^ 2 = (1 / 4 : ℝ) := by
    rw [Real.cos_pi_div_three]
    norm_num
  constructor
  · convert h6 using 1
    rw [← Real.cos_neg (Real.pi / 6)]
    congr 2; ring
  constructor
  · convert h6 using 1
    rw [← Real.cos_neg (Real.pi / 6)]
    congr 2; ring
  · convert h3 using 1
    rw [← Real.cos_neg (Real.pi / 3)]
    congr 2; ring

end Singlet

section FiniteLocalModels

/-- A common hidden-state distribution. The same weights are used for every setting pair. -/
structure FiniteLaw (Λ : Type*) [Fintype Λ] where
  mass : Λ → ℝ
  nonneg : ∀ hidden, 0 ≤ mass hidden
  total : ∑ hidden, mass hidden = 1

namespace FiniteLaw

variable {Λ : Type*} [Fintype Λ]

noncomputable def mean (law : FiniteLaw Λ) (f : Λ → ℝ) : ℝ :=
  ∑ hidden, law.mass hidden * f hidden

theorem mean_const (law : FiniteLaw Λ) (c : ℝ) : law.mean (fun _ => c) = c := by
  rw [mean, ← Finset.sum_mul, law.total, one_mul]

theorem mean_sub (law : FiniteLaw Λ) (f g : Λ → ℝ) :
    law.mean (fun x => f x - g x) = law.mean f - law.mean g := by
  simp [mean, mul_sub, Finset.sum_sub_distrib]

theorem zero_on_support (law : FiniteLaw Λ) (f : Λ → ℝ) (hf : ∀ hidden, 0 ≤ f hidden)
    (zeroMean : law.mean f = 0) {hidden : Λ} (positiveMass : 0 < law.mass hidden) : f hidden = 0 := by
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x (_ : x ∈ Finset.univ) => mul_nonneg (law.nonneg x) (hf x))).mp zeroMean
  exact (mul_eq_zero.mp (h hidden (Finset.mem_univ _))).resolve_left positiveMass.ne'

end FiniteLaw

def sameOdds (p q : ℝ) : ℝ := p * q + (1 - p) * (1 - q)
def differentOdds (p q : ℝ) : ℝ := p * (1 - q) + (1 - p) * q

theorem sameOdds_nonneg {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ sameOdds p q :=
  add_nonneg (mul_nonneg hp.1 hq.1) (mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2))

/-- Conditional independence plus perfect opposition forces opposite definite readings. -/
theorem deterministic_of_zero_same {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (h : sameOdds p q = 0) : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by
  have hrest := mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2)
  have hprod := mul_nonneg hp.1 hq.1
  have hpq : p * q = 0 := by
    unfold sameOdds at h
    linarith
  rcases mul_eq_zero.mp hpq with rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    simp [sameOdds] at h
    linarith
  · right
    refine ⟨?_, rfl⟩
    simp [sameOdds] at h
    linarith

/-- Factorized local response probabilities for the three equal menus in the lecture. -/
structure LocalSpinModel (Λ : Type*) [Fintype Λ] where
  law : FiniteLaw Λ
  alice : Λ → Fin 3 → ℝ
  bob : Λ → Fin 3 → ℝ
  alice_range : ∀ hidden a, alice hidden a ∈ Set.Icc (0 : ℝ) 1
  bob_range : ∀ hidden b, bob hidden b ∈ Set.Icc (0 : ℝ) 1

namespace LocalSpinModel

variable {Λ : Type*} [Fintype Λ]

noncomputable def same (M : LocalSpinModel Λ) (a b : Fin 3) : ℝ :=
  M.law.mean (fun hidden => sameOdds (M.alice hidden a) (M.bob hidden b))

noncomputable def different (M : LocalSpinModel Λ) (a b : Fin 3) : ℝ :=
  M.law.mean (fun hidden => differentOdds (M.alice hidden a) (M.bob hidden b))

theorem same_add_different (M : LocalSpinModel Λ) (a b : Fin 3) :
    M.same a b + M.different a b = 1 := by
  unfold same different FiniteLaw.mean
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ hidden, M.law.mass hidden := by
      apply Finset.sum_congr rfl
      intro hidden _
      unfold sameOdds differentOdds
      ring
    _ = 1 := M.law.total

/-- Finite-support EPR inference, including arbitrary stochastic local responses. -/
theorem epr_determinism (M : LocalSpinModel Λ) (s : Fin 3) (aligned : M.same s s = 0)
    {hidden : Λ} (inSupport : 0 < M.law.mass hidden) :
    (M.alice hidden s = 0 ∧ M.bob hidden s = 1) ∨ (M.alice hidden s = 1 ∧ M.bob hidden s = 0) := by
  apply deterministic_of_zero_same (M.alice_range hidden s) (M.bob_range hidden s)
  exact M.law.zero_on_support _ (fun x => sameOdds_nonneg (M.alice_range x s) (M.bob_range x s))
    aligned inSupport

private theorem three_setting_bits {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (h₀ : (a₀ = 0 ∧ b₀ = 1) ∨ (a₀ = 1 ∧ b₀ = 0))
    (h₁ : (a₁ = 0 ∧ b₁ = 1) ∨ (a₁ = 1 ∧ b₁ = 0))
    (h₂ : (a₂ = 0 ∧ b₂ = 1) ∨ (a₂ = 1 ∧ b₂ = 0)) :
    differentOdds a₀ b₁ + differentOdds a₁ b₂ ≤ 1 + differentOdds a₀ b₂ := by
  rcases h₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [differentOdds]

/-- The outer disagreement rate is at least the sum of the adjacent rates minus one. -/
theorem three_setting_bound (M : LocalSpinModel Λ) (aligned : ∀ s, M.same s s = 0) :
    M.different 0 1 + M.different 1 2 ≤ 1 + M.different 0 2 := by
  have weighted (hidden : Λ) :
      M.law.mass hidden * (differentOdds (M.alice hidden 0) (M.bob hidden 1) +
        differentOdds (M.alice hidden 1) (M.bob hidden 2)) ≤
      M.law.mass hidden * (1 + differentOdds (M.alice hidden 0) (M.bob hidden 2)) := by
    by_cases hw : 0 < M.law.mass hidden
    · exact mul_le_mul_of_nonneg_left (three_setting_bits
        (M.epr_determinism 0 (aligned 0) hw) (M.epr_determinism 1 (aligned 1) hw)
        (M.epr_determinism 2 (aligned 2) hw)) (M.law.nonneg hidden)
    · have zeroMass : M.law.mass hidden = 0 := le_antisymm (le_of_not_gt hw) (M.law.nonneg hidden)
      simp [zeroMass]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun hidden _ => weighted hidden)
  simp only [mul_add, Finset.sum_add_distrib, mul_one, M.law.total] at h
  exact h

/-- No finite factorized model with common weights reproduces Maudlin's singlet chart. -/
theorem no_local_lecture_model (M : LocalSpinModel Λ) :
    ¬ ∀ a b, M.different a b = singletDisagreement (lectureAngle a) (lectureAngle b) := by
  intro reproduces
  have aligned (s : Fin 3) : M.same s s = 0 := by
    have h := M.same_add_different s s
    rw [reproduces s s, singlet_aligned] at h
    linarith
  obtain ⟨h₀₁, h₁₂, h₀₂⟩ := lecture_angles
  have bound := M.three_setting_bound aligned
  rw [reproduces 0 1, reproduces 1 2, reproduces 0 2, h₀₁, h₁₂, h₀₂] at bound
  norm_num at bound

end LocalSpinModel

end FiniteLocalModels

section GeneralLocalModels

open MeasureTheory

private theorem integrable_abs_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (measurable : Measurable f) (bound : ∀ w, |f w| ≤ 1) :
    Integrable f μ := by
  refine (integrable_const (1 : ℝ)).mono' measurable.aestronglyMeasurable ?_
  exact ae_of_all μ (fun w => by simpa [Real.norm_eq_abs] using bound w)

/-- The probability of an up reading depends only on the local setting and the hidden state. -/
structure SpinResponse (Ω : Type*) [MeasurableSpace Ω] where
  up : Fin 3 → Ω → ℝ
  measurable_up : ∀ s, Measurable (up s)
  up_range : ∀ s w, up s w ∈ Set.Icc (0 : ℝ) 1

namespace SpinResponse

variable {Ω : Type*} [MeasurableSpace Ω]

def sameAt (A B : SpinResponse Ω) (a b : Fin 3) (w : Ω) : ℝ := sameOdds (A.up a w) (B.up b w)
def differentAt (A B : SpinResponse Ω) (a b : Fin 3) (w : Ω) : ℝ :=
  differentOdds (A.up a w) (B.up b w)

private theorem sameAt_nonneg (A B : SpinResponse Ω) (a b : Fin 3) (w : Ω) : 0 ≤ A.sameAt B a b w :=
  sameOdds_nonneg (A.up_range a w) (B.up_range b w)

private theorem differentAt_nonneg (A B : SpinResponse Ω) (a b : Fin 3) (w : Ω) :
    0 ≤ A.differentAt B a b w := by
  have ha := A.up_range a w
  have hb := B.up_range b w
  exact add_nonneg (mul_nonneg ha.1 (sub_nonneg.mpr hb.2)) (mul_nonneg (sub_nonneg.mpr ha.2) hb.1)

private theorem sameAt_add_differentAt (A B : SpinResponse Ω) (a b : Fin 3) (w : Ω) :
    A.sameAt B a b w + A.differentAt B a b w = 1 := by
  unfold sameAt differentAt sameOdds differentOdds
  ring

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem integrable_sameAt (A B : SpinResponse Ω) (a b : Fin 3) :
    Integrable (A.sameAt B a b) μ := by
  apply integrable_abs_le_one
  · have hA := A.measurable_up a
    have hB := B.measurable_up b
    unfold sameAt sameOdds
    fun_prop
  · intro w
    rw [abs_of_nonneg (A.sameAt_nonneg B a b w)]
    linarith [A.sameAt_add_differentAt B a b w, A.differentAt_nonneg B a b w]

private theorem integrable_differentAt (A B : SpinResponse Ω) (a b : Fin 3) :
    Integrable (A.differentAt B a b) μ := by
  apply integrable_abs_le_one
  · have hA := A.measurable_up a
    have hB := B.measurable_up b
    unfold differentAt differentOdds
    fun_prop
  · intro w
    rw [abs_of_nonneg (A.differentAt_nonneg B a b w)]
    linarith [A.sameAt_add_differentAt B a b w, A.sameAt_nonneg B a b w]

/-- EPR's determinism inference holds almost surely on any probability space. -/
theorem epr_almost_sure (A B : SpinResponse Ω) (s : Fin 3)
    (aligned : (∫ w, A.sameAt B s s w ∂μ) = 0) :
    ∀ᵐ w ∂μ, (A.up s w = 0 ∧ B.up s w = 1) ∨ (A.up s w = 1 ∧ B.up s w = 0) := by
  have zero := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all μ (A.sameAt_nonneg B s s)) (A.integrable_sameAt μ B s s)).mp aligned
  filter_upwards [zero] with w hw
  exact deterministic_of_zero_same (A.up_range s w) (B.up_range s w) hw

/-- The three-setting argument for factorized stochastic responses and any common law. -/
theorem no_local_lecture_model_general (A B : SpinResponse Ω) :
    ¬ ∀ a b, (∫ w, A.differentAt B a b w ∂μ) =
      singletDisagreement (lectureAngle a) (lectureAngle b) := by
  intro reproduces
  have aligned (s : Fin 3) : (∫ w, A.sameAt B s s w ∂μ) = 0 := by
    have normalized : (∫ w, (A.sameAt B s s w + A.differentAt B s s w) ∂μ) = 1 := by
      simp only [A.sameAt_add_differentAt B s s]
      simp
    rw [integral_add (A.integrable_sameAt μ B s s) (A.integrable_differentAt μ B s s),
      reproduces s s, singlet_aligned] at normalized
    linarith
  have pointwise : ∀ᵐ w ∂μ,
      A.differentAt B 0 1 w + A.differentAt B 1 2 w ≤ 1 + A.differentAt B 0 2 w := by
    filter_upwards [A.epr_almost_sure μ B 0 (aligned 0), A.epr_almost_sure μ B 1 (aligned 1),
      A.epr_almost_sure μ B 2 (aligned 2)] with w h₀ h₁ h₂
    exact LocalSpinModel.three_setting_bits h₀ h₁ h₂
  have bound := integral_mono_ae
    ((A.integrable_differentAt μ B 0 1).add (A.integrable_differentAt μ B 1 2))
    ((integrable_const (1 : ℝ)).add (A.integrable_differentAt μ B 0 2)) pointwise
  change (∫ w, (A.differentAt B 0 1 w + A.differentAt B 1 2 w) ∂μ) ≤
     (∫ w, (1 + A.differentAt B 0 2 w) ∂μ) at bound
  rw [integral_add (A.integrable_differentAt μ B 0 1) (A.integrable_differentAt μ B 1 2),
    integral_add (integrable_const (1 : ℝ)) (A.integrable_differentAt μ B 0 2),
    reproduces 0 1, reproduces 1 2, reproduces 0 2] at bound
  obtain ⟨h₀₁, h₁₂, h₀₂⟩ := lecture_angles
  rw [h₀₁, h₁₂, h₀₂] at bound
  norm_num at bound

end SpinResponse

private theorem almost_sure_of_mean_at_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {c : ℝ} (integrable : Integrable f μ)
    (upper : ∀ w, f w ≤ c) (meanAtUpper : (∫ w, f w ∂μ) = c) : ∀ᵐ w ∂μ, f w = c := by
  have deficit : (∫ w, (c - f w) ∂μ) = 0 := by
    rw [integral_sub (integrable_const c) integrable, meanAtUpper]
    simp
  have zero := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all μ (fun w => sub_nonneg.mpr (upper w))) ((integrable_const c).sub integrable)).mp deficit
  filter_upwards [zero] with w hw
  exact (sub_eq_zero.mp hw).symm

private theorem almost_sure_of_mean_at_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {c : ℝ} (integrable : Integrable f μ)
    (lower : ∀ w, c ≤ f w) (meanAtLower : (∫ w, f w ∂μ) = c) : ∀ᵐ w ∂μ, f w = c := by
  have upper (w : Ω) : -f w ≤ -c := neg_le_neg (lower w)
  have meanNeg : (∫ w, -f w ∂μ) = -c := by rw [integral_neg, meanAtLower]
  filter_upwards [almost_sure_of_mean_at_upper integrable.neg upper meanNeg] with w hw
  exact neg_injective hw

end GeneralLocalModels

section GHZ

open MeasureTheory

inductive GHZAxis where
  | x
  | z
  deriving DecidableEq

open GHZAxis

abbrev TripleBit := Bool × Bool × Bool

/-- Real GHZ representative adapted to the lecture's X/Z settings. Its squared norm is eight. -/
def ghzRaw (j : TripleBit) : ℝ := if j.1 = j.2.1 ∧ j.2.1 = j.2.2 then 1 else -1

def basisInput (axis : GHZAxis) (bit : Bool) : Bool :=
  match axis with
  | .x => !bit
  | .z => bit

def basisWeight (axis : GHZAxis) (bit : Bool) : ℝ :=
  match axis with
  | .x => 1
  | .z => if bit then -1 else 1

/-- Tensor product of the three Pauli actions evaluated at an output basis index. -/
def tripleAction (a b c : GHZAxis) (ψ : TripleBit → ℝ) (j : TripleBit) : ℝ :=
  basisWeight a j.1 * basisWeight b j.2.1 * basisWeight c j.2.2 *
    ψ (basisInput a j.1, basisInput b j.2.1, basisInput c j.2.2)

theorem ghzRaw_norm_sq : (∑ j, ghzRaw j * ghzRaw j) = 8 := by
  norm_num [ghzRaw, Fintype.sum_prod_type, Fintype.sum_bool]

/-- The four parity predictions used in Maudlin's account of Mermin's GHZ proof. -/
theorem ghz_parities (j : TripleBit) :
    tripleAction x x x ghzRaw j = ghzRaw j ∧
    tripleAction x z z ghzRaw j = -ghzRaw j ∧
    tripleAction z x z ghzRaw j = -ghzRaw j ∧
    tripleAction z z x ghzRaw j = -ghzRaw j := by
  obtain ⟨a, b, c⟩ := j
  cases a <;> cases b <;> cases c <;> norm_num [tripleAction, basisInput, basisWeight, ghzRaw]

noncomputable def ghzExpectation (a b c : GHZAxis) : ℝ :=
  (∑ j, ghzRaw j * tripleAction a b c ghzRaw j) / 8

private theorem ghz_expectation_of_eigenvalue (a b c : GHZAxis) (r : ℝ)
    (eigenvalue : ∀ j, tripleAction a b c ghzRaw j = r * ghzRaw j) : ghzExpectation a b c = r := by
  have numerator : (∑ j, ghzRaw j * tripleAction a b c ghzRaw j) = r * 8 := by
    rw [← ghzRaw_norm_sq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [eigenvalue j]
    ring
  rw [ghzExpectation, numerator]
  ring

theorem ghz_quantum_expectations :
    ghzExpectation x x x = 1 ∧ ghzExpectation x z z = -1 ∧
    ghzExpectation z x z = -1 ∧ ghzExpectation z z x = -1 := by
  refine ⟨ghz_expectation_of_eigenvalue x x x 1 ?_, ghz_expectation_of_eigenvalue x z z (-1) ?_,
    ghz_expectation_of_eigenvalue z x z (-1) ?_, ghz_expectation_of_eigenvalue z z x (-1) ?_⟩
  · intro j
    simpa using (ghz_parities j).1
  · intro j
    simpa using (ghz_parities j).2.1
  · intro j
    simpa using (ghz_parities j).2.2.1
  · intro j
    simpa using (ghz_parities j).2.2.2

/-- Real values already cannot satisfy the four equations, even before requiring signs. -/
theorem ghz_no_pointwise_values (a b c : GHZAxis → ℝ)
    (xxx : a x * b x * c x = 1) (xzz : a x * b z * c z = -1)
    (zxz : a z * b x * c z = -1) (zzx : a z * b z * c x = -1) : False := by
  have product : (a x * b x * c x) * (a x * b z * c z) * (a z * b x * c z) * (a z * b z * c x) =
      (a x * a z * b x * b z * c x * c z) ^ 2 := by ring
  rw [xxx, xzz, zxz, zzx] at product
  nlinarith [sq_nonneg (a x * a z * b x * b z * c x * c z)]

/-- Conditional sign expectations of a single wing, with values in [-1, 1]. -/
structure GHZResponse (Ω : Type*) [MeasurableSpace Ω] where
  value : GHZAxis → Ω → ℝ
  measurable_value : ∀ s, Measurable (value s)
  magnitude : ∀ s w, |value s w| ≤ 1

namespace GHZResponse

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Factorization gives the product of the three conditional mean signs. -/
def parityAt (A B C : GHZResponse Ω) (a b c : GHZAxis) (w : Ω) : ℝ :=
  A.value a w * B.value b w * C.value c w

private theorem parity_abs_le_one (A B C : GHZResponse Ω) (a b c : GHZAxis) (w : Ω) :
    |A.parityAt B C a b c w| ≤ 1 := by
  have multiply (u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |u * v| ≤ 1 := by
    rw [abs_mul]
    calc
      |u| * |v| ≤ 1 * |v| := mul_le_mul_of_nonneg_right hu (abs_nonneg v)
      _ ≤ 1 := by simpa using hv
  exact multiply _ _ (multiply _ _ (A.magnitude a w) (B.magnitude b w)) (C.magnitude c w)

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem integrable_parity (A B C : GHZResponse Ω) (a b c : GHZAxis) :
    Integrable (A.parityAt B C a b c) μ := by
  apply integrable_abs_le_one
  · exact ((A.measurable_value a).mul (B.measurable_value b)).mul (C.measurable_value c)
  · exact A.parity_abs_le_one B C a b c

/-- No factorized stochastic model on a common probability space has the four GHZ parities. -/
theorem no_local_ghz (A B C : GHZResponse Ω)
    (xxx : (∫ w, A.parityAt B C x x x w ∂μ) = 1)
    (xzz : (∫ w, A.parityAt B C x z z w ∂μ) = -1)
    (zxz : (∫ w, A.parityAt B C z x z w ∂μ) = -1)
    (zzx : (∫ w, A.parityAt B C z z x w ∂μ) = -1) : False := by
  have lower (a b c : GHZAxis) (w : Ω) := (abs_le.mp (A.parity_abs_le_one B C a b c w)).1
  have e₁ := almost_sure_of_mean_at_upper (A.integrable_parity μ B C x x x)
    (fun w => (abs_le.mp (A.parity_abs_le_one B C x x x w)).2) xxx
  have e₂ := almost_sure_of_mean_at_lower (A.integrable_parity μ B C x z z) (lower x z z) xzz
  have e₃ := almost_sure_of_mean_at_lower (A.integrable_parity μ B C z x z) (lower z x z) zxz
  have e₄ := almost_sure_of_mean_at_lower (A.integrable_parity μ B C z z x) (lower z z x) zzx
  have impossible : ∀ᵐ w ∂μ, False := by
    filter_upwards [e₁, e₂, e₃, e₄] with w h₁ h₂ h₃ h₄
    exact ghz_no_pointwise_values (fun s => A.value s w) (fun s => B.value s w)
      (fun s => C.value s w) h₁ h₂ h₃ h₄
  have zero : μ = 0 := by simpa using impossible
  have one : μ Set.univ = 1 := measure_univ
  rw [zero] at one
  simp at one

/-- The factorized model is incompatible with the explicit normalized quantum predictions. -/
theorem no_local_ghz_reproduction (A B C : GHZResponse Ω) :
    ¬ ∀ a b c, (∫ w, A.parityAt B C a b c w ∂μ) = ghzExpectation a b c := by
  intro reproduces
  obtain ⟨h₁, h₂, h₃, h₄⟩ := ghz_quantum_expectations
  exact A.no_local_ghz μ B C ((reproduces x x x).trans h₁) ((reproduces x z z).trans h₂)
    ((reproduces z x z).trans h₃) ((reproduces z z x).trans h₄)

end GHZResponse

end GHZ

section Contextuality

abbrev PairObservable := Matrix PairIndex PairIndex ℂ
local infix:75 " ⊗q " => Matrix.kronecker

private theorem pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem pauliZ_hermitian : pauliZ.IsHermitian := by
  change pauliZᴴ = pauliZ
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliZ, Matrix.conjTranspose_apply]

private theorem pauliXZ : pauliX * pauliZ = (-Complex.I) • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

private theorem pauliZX : pauliZ * pauliX = Complex.I • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

private theorem tensor_mul (A B C D : Observable) :
    (A ⊗q B) * (C ⊗q D) = (A * C) ⊗q (B * D) :=
  (Matrix.mul_kronecker_mul A C B D).symm

private theorem tensor_scales (r s : ℂ) (A B : Observable) :
    (r • A) ⊗q (s • B) = (r * s) • (A ⊗q B) := by
  change Matrix.kroneckerMap (· * ·) (r • A) (s • B) =
    (r * s) • Matrix.kroneckerMap (· * ·) A B
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]

private theorem tensor_hermitian (A B : Observable) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A ⊗q B) : PairObservable).IsHermitian := by
  change (A ⊗q B)ᴴ = A ⊗q B
  ext i j
  change star (A j.1 i.1 * B j.2 i.2) = A i.1 j.1 * B i.2 j.2
  have a : star (A j.1 i.1) = A i.1 j.1 := congrFun (congrFun hA i.1) j.1
  have b : star (B j.2 i.2) = B i.2 j.2 := congrFun (congrFun hB i.2) j.2
  rw [star_mul, a, b, mul_comm]

/-- A concrete two-qubit Mermin–Peres square for the discussion of contextuality. -/
def squareObservable (i j : Fin 3) : PairObservable :=
  (!![pauliX ⊗q 1, 1 ⊗q pauliX, pauliX ⊗q pauliX;
       1 ⊗q pauliZ, pauliZ ⊗q 1, pauliZ ⊗q pauliZ;
       pauliX ⊗q pauliZ, pauliZ ⊗q pauliX, pauliY ⊗q pauliY] :
       Matrix (Fin 3) (Fin 3) PairObservable) i j

def squareColumnSign (j : Fin 3) : ℝ := if j = 2 then -1 else 1

theorem square_observables_are_hermitian (i j : Fin 3) : (squareObservable i j).IsHermitian := by
  have one : (1 : Observable).IsHermitian := by simp [Matrix.IsHermitian]
  fin_cases i <;> fin_cases j <;> simp only [squareObservable, Matrix.of_apply] <;> apply tensor_hermitian <;>
    first | exact one | exact pauliX_hermitian | exact pauliY_hermitian | exact pauliZ_hermitian

theorem square_observables_are_involutions (i j : Fin 3) :
    squareObservable i j * squareObservable i j = 1 := by
  fin_cases i <;> fin_cases j <;>
    simp [squareObservable, ← Matrix.mul_kronecker_mul, pauliX_sq, pauliY_sq, pauliZ_sq]

/-- Each row's first two entries commute and multiply to its third. -/
theorem square_row_context (i : Fin 3) :
    squareObservable i 0 * squareObservable i 1 = squareObservable i 2 ∧
    squareObservable i 1 * squareObservable i 0 = squareObservable i 2 := by
  fin_cases i
  · simp [squareObservable, ← Matrix.mul_kronecker_mul]
  · simp [squareObservable, ← Matrix.mul_kronecker_mul]
  · change ((pauliX ⊗q pauliZ) * (pauliZ ⊗q pauliX) = pauliY ⊗q pauliY) ∧
      ((pauliZ ⊗q pauliX) * (pauliX ⊗q pauliZ) = pauliY ⊗q pauliY)
    constructor
    · rw [tensor_mul, pauliXZ, pauliZX, tensor_scales, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    · rw [tensor_mul, pauliXZ, pauliZX, tensor_scales, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- Each column's first two entries commute, with a minus sign in the last column. -/
theorem square_column_context (j : Fin 3) :
    squareObservable 0 j * squareObservable 1 j = (squareColumnSign j : ℂ) • squareObservable 2 j ∧
    squareObservable 1 j * squareObservable 0 j = (squareColumnSign j : ℂ) • squareObservable 2 j := by
  fin_cases j
  · simp [squareObservable, squareColumnSign, ← Matrix.mul_kronecker_mul]
  · simp [squareObservable, squareColumnSign, ← Matrix.mul_kronecker_mul]
  · change ((pauliX ⊗q pauliX) * (pauliZ ⊗q pauliZ) =
        (squareColumnSign 2 : ℂ) • (pauliY ⊗q pauliY)) ∧
      ((pauliZ ⊗q pauliZ) * (pauliX ⊗q pauliX) =
        (squareColumnSign 2 : ℂ) • (pauliY ⊗q pauliY))
    have sign : (squareColumnSign 2 : ℂ) = -1 := by norm_num [squareColumnSign]
    rw [sign]
    constructor
    · rw [tensor_mul, pauliXZ, tensor_scales, neg_mul_neg, Complex.I_mul_I]
    · rw [tensor_mul, pauliZX, tensor_scales, Complex.I_mul_I]

/-- A single value per cell cannot respect all six compatible measurement contexts. -/
theorem square_no_noncontextual_values (v : Fin 3 → Fin 3 → ℝ)
    (row : ∀ i, v i 0 * v i 1 * v i 2 = 1)
    (column : ∀ j, v 0 j * v 1 j * v 2 j = squareColumnSign j) : False := by
  have sameProduct :
      (v 0 0 * v 0 1 * v 0 2) * (v 1 0 * v 1 1 * v 1 2) * (v 2 0 * v 2 1 * v 2 2) =
      (v 0 0 * v 1 0 * v 2 0) * (v 0 1 * v 1 1 * v 2 1) * (v 0 2 * v 1 2 * v 2 2) := by ring
  rw [row 0, row 1, row 2, column 0, column 1, column 2] at sameProduct
  norm_num [squareColumnSign] at sameProduct

end Contextuality

section Controls

open MeasureTheory

/-- A common uniform hidden variable reproduces any one binary marginal via a threshold. -/
theorem uniform_threshold (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    volume {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ u ≤ p} = ENNReal.ofReal p := by
  have event : {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ u ≤ p} = Set.Icc 0 p := by
    ext u
    constructor
    · rintro ⟨⟨hu, _⟩, hup⟩
      exact ⟨hu, hup⟩
    · rintro ⟨hu, hup⟩
      exact ⟨⟨hu, hup.trans hp.2⟩, hup⟩
  rw [event, Real.volume_Icc, sub_zero]

theorem singlet_disagreement_range (a b : ℝ) : singletDisagreement a b ∈ Set.Icc (0 : ℝ) 1 := by
  rw [singlet_disagreement_formula]
  exact ⟨sq_nonneg _, Real.cos_sq_le_one _⟩

/-- The probability of a particular pair of binary readings with unbiased marginals. -/
noncomputable def pairMass (different : ℝ) (u v : Bool) : ℝ :=
  if u = v then (1 - different) / 2 else different / 2

theorem pairMass_nonneg {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (u v : Bool) :
    0 ≤ pairMass d u v := by
  unfold pairMass
  split <;> linarith [hd.1, hd.2]

theorem pairMass_left_marginal (d : ℝ) (u : Bool) : (∑ v, pairMass d u v) = 1 / 2 := by
  cases u <;> simp [pairMass] <;> ring

theorem pairMass_right_marginal (d : ℝ) (v : Bool) : (∑ u, pairMass d u v) = 1 / 2 := by
  cases v <;> simp [pairMass] <;> ring

theorem pairMass_total (d : ℝ) : (∑ outcome : Bool × Bool, pairMass d outcome.1 outcome.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [pairMass_left_marginal]
  norm_num

/-- With setting-dependent weights, local readings can return the two stored bits. -/
noncomputable def settingDependentLaw (a b : ℝ) : FiniteLaw (Bool × Bool) where
  mass outcome := pairMass (singletDisagreement a b) outcome.1 outcome.2
  nonneg outcome := pairMass_nonneg (singlet_disagreement_range a b) outcome.1 outcome.2
  total := pairMass_total _

theorem setting_dependent_disagreement (a b : ℝ) :
    (settingDependentLaw a b).mean (fun outcome => if outcome.1 = outcome.2 then 0 else 1) =
      singletDisagreement a b := by
  simp [settingDependentLaw, FiniteLaw.mean, pairMass, Fintype.sum_prod_type]

end Controls

section CHSH

/-- The algebraic local bound allows stochastic responses in [-1, 1]. -/
theorem chsh_scalar_bound (a₀ a₁ b₀ b₁ : ℝ)
    (ha₀ : |a₀| ≤ 1) (ha₁ : |a₁| ≤ 1) (hb₀ : |b₀| ≤ 1) (hb₁ : |b₁| ≤ 1) :
    |a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁)| ≤ 2 := by
  have range₀ := abs_le.mp hb₀
  have range₁ := abs_le.mp hb₁
  have envelope : |b₀ + b₁| + |b₀ - b₁| ≤ 2 := by
    rcases le_total 0 (b₀ + b₁) with hsum | hsum <;>
      rcases le_total 0 (b₀ - b₁) with hdiff | hdiff
    · rw [abs_of_nonneg hsum, abs_of_nonneg hdiff]
      linarith [range₀.2]
    · rw [abs_of_nonneg hsum, abs_of_nonpos hdiff]
      linarith [range₁.2]
    · rw [abs_of_nonpos hsum, abs_of_nonneg hdiff]
      linarith [range₁.1]
    · rw [abs_of_nonpos hsum, abs_of_nonpos hdiff]
      linarith [range₀.1]
  calc
    _ ≤ |a₀ * (b₀ + b₁)| + |a₁ * (b₀ - b₁)| := abs_add_le _ _
    _ ≤ |b₀ + b₁| + |b₀ - b₁| := by
      rw [abs_mul, abs_mul]
      exact add_le_add (by simpa using mul_le_mul_of_nonneg_right ha₀ (abs_nonneg (b₀ + b₁)))
        (by simpa using mul_le_mul_of_nonneg_right ha₁ (abs_nonneg (b₀ - b₁)))
    _ ≤ 2 := envelope

noncomputable def standardSingletCHSH : ℝ :=
  let u := Real.sqrt 2 / 2
  let E x z x' z' := singletExpectation (Matrix.kronecker (planarSpin x z) (planarSpin x' z'))
  E 0 1 u u + E 0 1 (-u) u + E 1 0 u u - E 1 0 (-u) u

theorem standard_singlet_chsh_value : standardSingletCHSH = -2 * Real.sqrt 2 := by
  simp only [standardSingletCHSH, singlet_planar_correlation]
  ring

theorem standard_singlet_chsh_violation : 2 < |standardSingletCHSH| := by
  rw [standard_singlet_chsh_value, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  norm_num
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

end CHSH

section Measurement

/-- Two record sectors for a calibrated measurement with two distinguishable readings. -/
def DefiniteRecord {L R : Type*} [Zero L] [Zero R] (state : L × R) : Prop :=
  state.1 = 0 ∨ state.2 = 0

/-- Maudlin's linearity argument under the stated pure-state record criterion. -/
theorem calibrated_superposition_not_definite
    {V L R : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup L] [Module ℂ L] [AddCommGroup R] [Module ℂ R]
    (U : V →ₗ[ℂ] L × R) {v₀ v₁ : V} {r₀ : L} {r₁ : R}
    (calibrate₀ : U v₀ = (r₀, 0)) (calibrate₁ : U v₁ = (0, r₁))
    (record₀ : r₀ ≠ 0) (record₁ : r₁ ≠ 0) {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ¬ DefiniteRecord (U (α • v₀ + β • v₁)) := by
  have evolves : U (α • v₀ + β • v₁) = (α • r₀, β • r₁) := by
    simp [calibrate₀, calibrate₁]
  rw [evolves]
  exact fun h => h.elim (smul_ne_zero hα record₀) (smul_ne_zero hβ record₁)

end Measurement

end MaudlinQuantum

#print axioms MaudlinQuantum.no_additive_qubit_valuation
#print axioms MaudlinQuantum.trace_expectation_add
#print axioms MaudlinQuantum.singlet_disagreement_formula
#print axioms MaudlinQuantum.lecture_angles
#print axioms MaudlinQuantum.LocalSpinModel.no_local_lecture_model
#print axioms MaudlinQuantum.SpinResponse.epr_almost_sure
#print axioms MaudlinQuantum.SpinResponse.no_local_lecture_model_general
#print axioms MaudlinQuantum.ghz_quantum_expectations
#print axioms MaudlinQuantum.GHZResponse.no_local_ghz_reproduction

#print axioms MaudlinQuantum.square_observables_are_hermitian
#print axioms MaudlinQuantum.square_observables_are_involutions
#print axioms MaudlinQuantum.square_row_context
#print axioms MaudlinQuantum.square_column_context
#print axioms MaudlinQuantum.square_no_noncontextual_values
#print axioms MaudlinQuantum.uniform_threshold
#print axioms MaudlinQuantum.pairMass_left_marginal
#print axioms MaudlinQuantum.pairMass_right_marginal
#print axioms MaudlinQuantum.setting_dependent_disagreement
#print axioms MaudlinQuantum.chsh_scalar_bound
#print axioms MaudlinQuantum.standard_singlet_chsh_violation
#print axioms MaudlinQuantum.calibrated_superposition_not_definite
