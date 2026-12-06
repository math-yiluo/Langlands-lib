import Langlands.Cohomology.TopologicalCohomologyPullbackLimits

/-! # Projections of the direct-image coefficient map on limits -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Cohomology.TopologicalDerivedSections

variable {X Y : TopCat.{u}} (R : Type u) [CommRing R] (f : X ⟶ Y)
  {I : Type u} [Category.{u} I]

set_option hygiene false in
local notation "adj" => TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) f
set_option hygiene false in
local notation "P" => TopCat.Sheaf.pullback (ModuleCat.{u} R) f
set_option hygiene false in
local notation "D" => TopCat.Sheaf.pushforward (ModuleCat.{u} R) f

variable {A : I ⥤ ModuleSheaf Y R} {B : I ⥤ ModuleSheaf X R} [HasLimit A] [HasLimit B]

/-- In the direct-image convention, the coefficient map on the limits
commutes with the projections to each stage. -/
@[reassoc]
theorem limitPullbackCoefficientMap_homEquiv_π (a : A ⋙ P ⟶ B) (j : I) :
    ((adj).homEquiv _ _) (limitPullbackCoefficientMap R f a) ≫ (D).map (limit.π B j) =
      limit.π A j ≫ ((adj).homEquiv _ _) (a.app j) := by
  rw [← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_left]
  congr 1
  change (limit.post A P ≫ limMap a) ≫ limit.π B j =
    (P).map (limit.π A j) ≫ a.app j
  rw [Category.assoc, limMap_π, limit.post_π_assoc]

end Langlands.Cohomology.TopologicalDerivedSections
