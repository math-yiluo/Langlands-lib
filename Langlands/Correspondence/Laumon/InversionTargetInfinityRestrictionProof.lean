import Langlands.Correspondence.Laumon.LocalFourierExchangedCompositionReduction
import Langlands.Correspondence.Laumon.InversionTargetEndRestriction

/-!
# Proof of the restriction of the inversion target at the dual infinity

`InversionTargetInfinityRestrictionStatement` is the case `e = .dualInfinity`, `n = 1` of
`inversionTargetEndRestrictionIso`.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **The inversion target restricts at the dual infinity to the restriction**: for a lisse sheaf
`F` on `𝔾_m`, `a'^*(𝓗⁻¹(a^*(j_!F[1]) ⊗ ℚ̄_ℓ(-1))|η_∞')(1) ≅ F|η_∞'`, naturally in `F`. -/
theorem inversionTargetInfinityRestriction : InversionTargetInfinityRestrictionStatement.{u} :=
  fun k _ _ ℓ _ _ => ⟨inversionTargetEndRestrictionIso k ℓ .dualInfinity 1⟩

end Langlands.Henniart.Laumon
