import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.TorsionCompletionSwanIndependenceProof
import Langlands.Correspondence.Laumon.TorsionEulerPoincareFormulaReduction
import Langlands.Correspondence.Laumon.GaloisCoverInductionProof

/-!
# The finite-coefficient Euler–Poincaré formula from two steps of Raynaud's proof

`TorsionEulerPoincareStatement` (module `Langlands.Correspondence.Laumon.EulerPoincare`) is the
Grothendieck–Ogg–Shafarevich formula with coefficients in a finite field (Raynaud 1965,
Théorème 1). This module proves that it follows from two of the steps stated in
`Langlands.Correspondence.Laumon.TorsionEulerPoincareFormulaSteps`:

* `TorsionFinitePushforwardStatement` (Raynaud, §4, Lemme 1: the formula for a sheaf on a finite
  cover and for its direct image are equivalent);
* `TorsionPrimeToCharGaloisCoverStatement` (Raynaud, §4, Lemme 2 and the end of the proof of
  Théorème 1: the formula for sheaves trivialized by a Galois cover of order prime to `ℓ`).

The other inputs are proved in the Library: the finiteness clauses
(`finiteDimensional_torsionCompactCohomology`, `finite_support_finrank_torsionCompactCohomology`),
the independence of the Swan conductor from the completion choice
(`torsionCompletionSwanIndependence`), the induction step `galoisCoverInduction`, the additivity
of the Swan conductor and Artin's induction theorem for modular representations (used in
`torsionEulerPoincareFormulaStatement_of_reductionInputs`).
-/

universe u

namespace Langlands.Henniart.Laumon

/-- The finite-pushforward step `TorsionFinitePushforwardStatement` and the prime-to-`ℓ` Galois
cover step `TorsionPrimeToCharGaloisCoverStatement` of Raynaud's proof imply the
finite-coefficient Euler–Poincaré formula `TorsionEulerPoincareStatement`. -/
def TorsionEulerPoincareReductionStatement : Prop :=
  TorsionFinitePushforwardStatement.{u} → TorsionPrimeToCharGaloisCoverStatement.{u} →
    TorsionEulerPoincareStatement.{u}

/-- `TorsionEulerPoincareReductionStatement`: clause 3 is `torsionCompletionSwanIndependence`,
clause 4 is `torsionEulerPoincareFormulaStatement_of_reductionInputs` with the induction step
`galoisCoverInduction`, and `torsionEulerPoincareStatement_of_inputs` adds the finiteness
clauses. -/
theorem torsionEulerPoincareReduction : TorsionEulerPoincareReductionStatement.{u} :=
  fun hb he ↦ torsionEulerPoincareStatement_of_inputs torsionCompletionSwanIndependence
    (torsionEulerPoincareFormulaStatement_of_reductionInputs hb galoisCoverInduction he)

end Langlands.Henniart.Laumon
