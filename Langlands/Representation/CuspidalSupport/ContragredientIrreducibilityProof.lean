import Langlands.Representation.CuspidalSupport.ContragredientIrreducibilityFromInputsProof
import Langlands.Representation.CuspidalSupport.UniformAdmissibilityProof
import Langlands.Representation.Exponents.LeviJacquetContragredientProof

/-! # Proof of `ContragredientIrreducibilityStatement`

Renard 2026, VI.2.2, Corollary (printed p.140 / PDF p.146): a smooth complex
representation of `G(F)` is irreducible (resp. irreducible supercuspidal) if and only if
its smooth contragredient is.

The conditional theorem `contragredientIrreducibilityFromInputs` derives the statement from
Jacquet's theorem (VI.2.2, Theorem: irreducible smooth representations are admissible) and
the second Theorem of VI.9.6 (`r_{P̄}^G(π̃) ≅ (r_P^G π)~`). Both are proved in the Library,
by `rationalPointsIrreducibleAdmissible` and `leviJacquetContragredient`; this module
applies the conditional theorem to them.
-/

universe u v

namespace Langlands.CuspidalSupport

/-- **Renard VI.2.2, Corollary.** For every smooth complex representation `π` of `G(F)`,
`π` is irreducible if and only if `π̃` is, and `π` is irreducible supercuspidal if and only
if `π̃` is. -/
theorem contragredientIrreducibility : ContragredientIrreducibilityStatement.{u, v} :=
  contragredientIrreducibilityFromInputs.{u, v}
    rationalPointsIrreducibleAdmissible.{u, v}
    Aubert.General.RepresentedParabolic.leviJacquetContragredient.{u, v}

end Langlands.CuspidalSupport
