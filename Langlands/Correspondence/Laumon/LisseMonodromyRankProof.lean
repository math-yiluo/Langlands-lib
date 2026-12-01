import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FourierZeroExtensionInputs
import WeilConjectures.SixFunctors.ProEtale.Adic.IrreducibleLisse
import WeilConjectures.SixFunctors.ProEtale.Adic.IrreducibleLisseQuotients

/-!
# The monodromy of a lisse sheaf has its rank

This module proves `Langlands.Henniart.Laumon.LisseMonodromyRankStatement`: for a lisse sheaf `F`
on an integral scheme `Y` and a point `g : Spec K → Y` with values in a field, the monodromy
representation of `Gal(Ω/K)` on the stalk of `g^*F` has dimension the rank of `F`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- **The monodromy of a lisse sheaf has its rank** (`LisseMonodromyRankStatement`). -/
theorem lisseMonodromyRank : LisseMonodromyRankStatement.{u} := by
  intro ℓ _ Y _ K Ω _ _ _ _ g F
  exact (finrank_geometricStalkFunctor_upperStar (l := ℓ) g F.obj
      (fieldGeometricPoint K Ω)).trans
    (IsAdicLisseSheaf.finrank_geometricStalkFunctor_eq F.property
      (fieldGeometricPoint K Ω ≫ g) (genericGeometricPoint Y))

end Langlands.Henniart.Laumon
