import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CurvePerverseLocalTerms
import Langlands.Correspondence.Laumon.CohomologySheafWeilVanishing
import WeilConjectures.WeilSheaf.SupportUpperStar

/-!
# Vanishing of a cohomology sheaf on an open from its closed stalks

This module proves `ClosedStalkVanishingStatement`. Let `K` be a bounded constructible complex on
a separated quasi-compact `k`-scheme `X` locally of finite type over a finite field `k`, `i` an
integer and `U` an open of `X` such that the geometric stalk of `𝓗ⁱ` of the Weil realization of
`K` vanishes at every closed point of `X` lying in `U`. Then `𝓗ⁱK` restricts to zero on `U`.

The closed points of `U` map to closed points of `X` in `U`, which lie outside the support of
`𝓗ⁱ` of the Weil realization (`stalkDimension_eq_zero_iff`), so the Weil pullback of that sheaf
to `U` vanishes (`AlgebraicGeometry.WeilSheaf.isZero_upperStar_of_forall_notMem_support`), and
hence so does the restriction of `𝓗ⁱK` (`isZero_restrict_curveCohomologySheaf_iff`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- **Vanishing on an open from the closed stalks.** If the geometric stalks of `𝓗ⁱ` of the Weil
realization of `K` vanish at all closed points of an open `U`, then `𝓗ⁱK` restricts to zero on
`U`. -/
theorem closedStalkVanishing : ClosedStalkVanishingStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ K i U hU
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : LocallyOfFiniteType (U.toScheme ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (U.ι ≫ X.hom))
  refine (isZero_restrict_curveCohomologySheaf_iff k ℓ X K i U).mp ?_
  refine WeilSheaf.isZero_upperStar_of_forall_notMem_support U.ι _ fun y ↦ ?_
  exact (stalkDimension_eq_zero_iff K i _).mp (hU _ y.1.2)

end Langlands.Henniart.Laumon
