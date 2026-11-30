import Langlands.Correspondence.Laumon.AffineLineCompactCohomology
import Langlands.Correspondence.Laumon.ArithmeticAffineLineCohomology

/-!
# The arithmetic compact cohomology of the constant affine-line complex

The bounded constructible calculation `arithmeticAffineLineLowerShriekUnitIso` is transferred
to the projective-line compactification of the affine line and to the ambient derived category
by compactification independence of the compactly supported pushforward.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- The compactly supported cohomology of the arithmetic affine line is `ℚ̄_ℓ(-1)[-2]`. -/
theorem affineLineCompactCohomology : AffineLineCompactCohomologyStatement.{u} := by
  intro k _ _ ℓ _ _
  let a := fourierLineStructure k
  let c : Compactification a.left := affineTraceLineCompactification (Spec (.of k))
  let e := boundedConstructibleLowerShriekOfCompactificationIso'_padicAlgCl ℓ
    (f := a) c (compactificationOverField a)
  let h := boundedConstructibleLowerShriekOfCompactificationCompatibility ℓ (f := a) c
  exact ⟨(h.app (𝟙_ _)).symm ≪≫
    (boundedConstructible _).ι.mapIso (e.app (𝟙_ _) ≪≫ arithmeticAffineLineLowerShriekUnitIso k ℓ)⟩

end Langlands.Henniart.Laumon
