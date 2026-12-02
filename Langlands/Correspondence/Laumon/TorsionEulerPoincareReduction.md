# The finite-coefficient Euler–Poincaré formula from two steps of Raynaud's proof

`TorsionEulerPoincareStatement` in [`EulerPoincare`](EulerPoincare.md) is the
Grothendieck–Ogg–Shafarevich formula with coefficients in a finite field (Raynaud 1965, §3,
Théorème 1, p. 133, proved in §4, pp. 133–137). Let `X` be a proper smooth integral curve over a
finite field `k`, `U ⊆ X` a nonempty open, `Λ` a finite field whose characteristic differs from
that of `k`, and `F` a finite locally constant étale sheaf of `Λ`-modules on `U`. Then the groups
`H^i_c(U_k̄, F)` are finite-dimensional, only finitely many are nonzero, completion choices exist
at the closed points `z ∉ U` and the Swan conductor `torsionPointSwan Λ U F z` is the one computed
with any of them, and
`χ_c(U_k̄, F) = rank(F) · χ_c(U_k̄, Λ) - Σ_{z ∉ U} deg(z) · sw_z(F)`.

This module reduces the statement to two of the steps of Raynaud's proof stated in
[`TorsionEulerPoincareFormulaSteps`](TorsionEulerPoincareFormulaSteps.md). It does not prove
these two steps, so it does not prove `TorsionEulerPoincareStatement` outright.

## Statement

`TorsionEulerPoincareReductionStatement`:

`TorsionFinitePushforwardStatement → TorsionPrimeToCharGaloisCoverStatement → TorsionEulerPoincareStatement`,

all in universe `u`.

- `TorsionFinitePushforwardStatement` (Raynaud, §4, Lemme 1, pp. 133–134): for a finite morphism
  `f : Y ⟶ X` of proper smooth integral curves over `k`, étale over `U`, and a finite locally
  constant sheaf `G` on `f⁻¹(U)`, the formula holds for `G` on `f⁻¹(U)` if and only if it holds
  for the direct image of `G` on `U`.
- `TorsionPrimeToCharGaloisCoverStatement` (Raynaud, §4, Lemme 2, pp. 134–136, and the end of the
  proof of Théorème 1, p. 137): the formula holds for a sheaf `F` whose pullback to a connected
  finite étale Galois cover of `U` with group of order prime to the characteristic of `Λ` is
  constant.

The provenance is derived: the statement is the implication, in Raynaud's proof of Théorème 1
(§4, pp. 133–137), from these two lemmas to the theorem, the other steps of the proof being
proved in the Library.

## Proof

`torsionEulerPoincareReduction : TorsionEulerPoincareReductionStatement.{u}`. Given the two
steps `hb` and `he`, `torsionEulerPoincareStatement_of_inputs` (in
[`TorsionEulerPoincareInputs`](TorsionEulerPoincareInputs.md)) gives the statement from

- clause 3, `torsionCompletionSwanIndependence` (in
  [`TorsionCompletionSwanIndependenceProof`](TorsionCompletionSwanIndependenceProof.md));
- clause 4, `TorsionEulerPoincareFormulaStatement`, which is
  `torsionEulerPoincareFormulaStatement_of_reductionInputs hb galoisCoverInduction he` (in
  [`TorsionEulerPoincareFormulaReduction`](TorsionEulerPoincareFormulaReduction.md)), with the
  induction step `galoisCoverInduction : GaloisCoverInductionStatement.{u}` (in
  [`GaloisCoverInductionProof`](GaloisCoverInductionProof.md)). That reduction also uses the
  additivity of the torsion Swan conductor (`torsionCompletionSwanAdditivity`) and Artin's
  induction theorem for modular representations (`Langlands.FiniteRep.modularArtinInduction`).

`torsionEulerPoincareStatement_of_inputs` itself supplies clauses 1 and 2
(`finiteDimensional_torsionCompactCohomology`, `finite_support_finrank_torsionCompactCohomology`
in [`TorsionCompactCohomologyFinite`](TorsionCompactCohomologyFinite.md)).
