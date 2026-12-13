# Bell, EPR, and contextuality in Lean 4

An independent formalization of the mathematical proof sequence in Tim Maudlin’s lecture *Locality Is Dead. It’s Out the Window.*, with a companion proof from *Three Measurement Problems*. The central result connects the quantum singlet calculation to Maudlin’s 75% argument on an arbitrary hidden-state probability space. [Lecture](https://www.youtube.com/watch?v=XVZzuIUZveg) · [What Bell Did](https://arxiv.org/abs/1408.1826)

## Results

| Argument | Lean declarations | Source |
|---|---|---|
| Von Neumann’s additivity assumption | `no_additive_pauli_outcomes` and `no_additive_qubit_valuation` give the one-qubit spectral obstruction. `trace_expectation_add` gives the state-level equation. | [Lecture, 1:23:40](https://www.youtube.com/watch?v=XVZzuIUZveg&t=5020s) · [Bell 1966, sections II–III](https://doi.org/10.1103/RevModPhys.38.447) |
| One-particle spin and singlet statistics | `transverse_spin_unbiased`, `spinAt_sq`, `singlet_disagreement_formula`, and `lecture_angles` verify spin operators and derive the quantum rates 3/4, 3/4, and 1/4. | [Lecture, 41:00](https://www.youtube.com/watch?v=XVZzuIUZveg&t=2460s) · [Lecture, 2:06:32](https://www.youtube.com/watch?v=XVZzuIUZveg&t=7592s) |
| EPR and Bell’s three-setting contradiction | `SpinResponse.epr_almost_sure` derives definite opposite readings from exact aligned anticorrelation and factorization. `SpinResponse.no_local_lecture_model_general` rules out a factorized account with a common distribution over hidden states. `LocalSpinModel.no_local_lecture_model` checks the finite chart directly. | [Lecture, 10:40](https://www.youtube.com/watch?v=XVZzuIUZveg&t=640s) · [Lecture, 2:14:00](https://www.youtube.com/watch?v=XVZzuIUZveg&t=8040s) · [Bell 1964](https://doi.org/10.1103/PhysicsPhysiqueFizika.1.195) |
| GHZ and Mermin’s parity argument | `ghz_quantum_expectations` verifies four X/Z predictions on an explicit state. `GHZResponse.no_local_ghz_reproduction` proves the contradiction for stochastic factorized models on an arbitrary common probability space. | [Lecture, 2:54:40](https://www.youtube.com/watch?v=XVZzuIUZveg&t=10480s) · [Mermin 1990](https://doi.org/10.1103/PhysRevLett.65.3373) |
| Contextuality | `square_observables_are_hermitian`, `square_observables_are_involutions`, `square_row_context`, and `square_column_context` verify the two-qubit Mermin–Peres square. `square_no_noncontextual_values` formalizes its parity contradiction. | [Lecture, 1:41:15](https://www.youtube.com/watch?v=XVZzuIUZveg&t=6075s) · [Mermin 1990](https://doi.org/10.1103/PhysRevLett.65.3373) · [General Kochen–Specker proof in Lean](https://github.com/zblore/kochen-specker-lean) |
| No-signalling and setting independence | `pairMass_left_marginal` and `pairMass_right_marginal` give setting-independent marginals for the unbiased table with the singlet disagreement rate. `setting_dependent_disagreement` constructs local responses using a separate distribution for each setting pair. `uniform_threshold` supplies a deterministic construction for a single binary marginal. | [Lecture, chapter 21](https://podappear.com/episodes/307452) · [Lecture, 3:11:43](https://www.youtube.com/watch?v=XVZzuIUZveg&t=11503s) · [Bell 1966, section II](https://doi.org/10.1103/RevModPhys.38.447) |
| CHSH | `chsh_scalar_bound` checks the pointwise bound 2 for stochastic local responses. `standard_singlet_chsh_violation` computes a concrete quantum violation from the singlet. | [Lecture, 2:28:38](https://www.youtube.com/watch?v=XVZzuIUZveg&t=8918s) · [Mathlib’s CHSH and Tsirelson file](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Star/CHSH.html) |
| Measurement linearity | `calibrated_superposition_not_definite` proves that linear evolution of a genuine superposition has nonzero components in both calibrated record sectors. The conclusion uses the pure-state record criterion stated in the theorem. | [Maudlin, Three Measurement Problems, section I](https://cqi.inf.usi.ch/qic/95_Maudlin.pdf) |

The two-particle calculation rotates the lecture’s −60°, 0°, and 60° settings together to 0°, 60°, and 120°. Opposite readings have product −1. Their probability is (1 − E)/2, where E is the spin product expectation. The Bell proof uses three aligned and three off-diagonal setting pairs.

For the general impossibility theorems, one probability law represents setting independence. The conditional products encode factorization, and each reading is binary. The contextuality result is the four-dimensional Mermin–Peres witness. The von Neumann result is the three-observable obstruction in dimension two. Claims about the ontology of pilot-wave theory, many-worlds, or spacetime concern the physical interpretation of the formal statements.

## Reproduce

Use the version in the toolchain file. From the project directory, run the following commands.

```sh
lake update
lake exe cache get
lake build
```

The package pins Mathlib v4.36.0 by commit. The source also runs in the official Lean Playground with the stable Mathlib project. [Lean Playground](https://live.lean-lang.org/) · [Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/v4.36.0)

## Verification

The full source passed in the official playground on Lean 4.36.0 with warnings treated as errors. Its 21 axiom reports list only Lean’s standard axioms used by Mathlib, namely `propext`, `Classical.choice`, and `Quot.sound`. The source in this package matches the checked source byte for byte. The Lake commands above provide a separate local reproduction path.

An independent exact check enumerated all eight three-setting instruction tables and all 64 deterministic GHZ tables. It found zero solutions for the four GHZ constraints and eight solutions when any one constraint was removed. It also checked the GHZ state against the four tensor-product matrices by integer arithmetic.

The SHA-256 of `MaudlinQuantum.lean` is `9ee6e4124f89306e6cb5536be02874f0377ac118990cd8737998a5a83f52ef51`.
