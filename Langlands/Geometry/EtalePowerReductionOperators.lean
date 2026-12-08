import Langlands.Cohomology.DivisibleSystem.PowerReductionMaps
import Langlands.Geometry.EtaleInverseImageLinear
import Langlands.Geometry.EtaleTorsorStageTrace

/-! # Étale correspondence maps on intermediate scalar-power reductions -/

noncomputable section

namespace Langlands.Geometry.EtalePowerReduction

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open EtaleDerivedSections EtaleInverseImage EtaleDerivedGlobalPullback EtaleTorsorTrace
open Langlands.Cohomology.PowerReductionRefinement
open Langlands.Shimura.Coefficients

universe u wX wY wR

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R : Type u} [CommRing R] (a : R) {X Y : Scheme.{u}} (f : Y ⟶ X)
variable (L : ℕᵒᵖ ⥤ ModuleSheaf X R) {M : ℕᵒᵖ ⥤ ModuleSheaf Y R}

private theorem inverseImage_map_scalarPower (n : ℕ) (F : ModuleSheaf X R) :
    (inverseImage f R).map (a ^ n • 𝟙 F) = a ^ n • 𝟙 ((inverseImage f R).obj F) := by
  rw [Functor.map_smul, (inverseImage f R).map_id]

/-- Inverse image commutes with the intermediate scalar-power quotients. -/
def refinedPowerInverseImageIso :
    refinedPowerSystem a L ⋙ inverseImage f R ≅ refinedPowerSystem a (L ⋙ inverseImage f R) :=
  refinedPowerWhiskerIso a L a (inverseImage f R) (inverseImage_map_scalarPower a f)

/-- A forward coefficient map of inverse systems induces a forward map of
the intermediate reductions. -/
def refinedPowerPullbackCoefficient (α : L ⋙ inverseImage f R ⟶ M) :
    refinedPowerSystem a L ⋙ inverseImage f R ⟶ refinedPowerSystem a M :=
  (refinedPowerInverseImageIso a f L).hom ≫ refinedPowerMap a α

@[reassoc]
theorem projection_refinedPowerPullbackCoefficient (α : L ⋙ inverseImage f R ⟶ M) (i : ℕᵒᵖ) :
    (inverseImage f R).map ((refinedPowerProjection a L).app i) ≫
        (refinedPowerPullbackCoefficient a f L α).app i =
      α.app i ≫ (refinedPowerProjection a M).app i := by
  have h := map_projection_refinedPowerWhiskerIso_hom a L a (inverseImage f R)
    (inverseImage_map_scalarPower a f) i
  simp only [refinedPowerPullbackCoefficient, refinedPowerInverseImageIso, NatTrans.comp_app]
  rw [← Category.assoc, h, refinedPowerMap_app_projection]

/-- A reverse coefficient map of inverse systems induces a reverse map on
the intermediate reductions. -/
def refinedPowerTraceCoefficient (δ : M ⟶ L ⋙ inverseImage f R) :
    refinedPowerSystem a M ⟶ refinedPowerSystem a L ⋙ inverseImage f R :=
  refinedPowerMap a δ ≫ (refinedPowerInverseImageIso a f L).inv

@[reassoc]
theorem projection_refinedPowerTraceCoefficient (δ : M ⟶ L ⋙ inverseImage f R) (i : ℕᵒᵖ) :
    (refinedPowerProjection a M).app i ≫ (refinedPowerTraceCoefficient a f L δ).app i =
      δ.app i ≫ (inverseImage f R).map ((refinedPowerProjection a L).app i) := by
  have h := projection_refinedPowerWhiskerIso_inv a L a (inverseImage f R)
    (inverseImage_map_scalarPower a f) i
  simp only [refinedPowerTraceCoefficient, refinedPowerInverseImageIso, NatTrans.comp_app]
  rw [refinedPowerMap_app_projection_assoc, h]

section Pullback

variable [HasDerivedCategory.{wX} (ModuleSheaf X R)] [HasDerivedCategory.{wY} (ModuleSheaf Y R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

/-- The quotient projections intertwine cohomological pullback with the
induced map on intermediate reductions. -/
theorem cohomologyPullbackWithCoefficients_refinedPower (α : L ⋙ inverseImage f R ⟶ M)
    (i : ℕᵒᵖ) (q : ℕ) :
    (cohomology X R q).map ((refinedPowerProjection a L).app i) ≫
        cohomologyPullbackWithCoefficients f R q ((refinedPowerPullbackCoefficient a f L α).app i) =
      cohomologyPullbackWithCoefficients f R q (α.app i) ≫
        (cohomology Y R q).map ((refinedPowerProjection a M).app i) := by
  simp only [cohomologyPullbackWithCoefficients, Category.assoc]
  rw [cohomologyPullback_naturality_assoc, ← (cohomology Y R q).map_comp,
    projection_refinedPowerPullbackCoefficient, Functor.map_comp]

end Pullback

variable {Γ : Type u} [Group Γ] [Fintype Γ] (P : Action X.Etale Γ)
variable (hP : IsFiniteGeometricTorsor X P)

/-- The quotient projections intertwine the torsor trace with the induced
trace on intermediate reductions, including the reverse coefficient map. -/
theorem stageTrace_refinedPower {M' : ℕᵒᵖ ⥤ ModuleSheaf P.V.left R}
    (δ : M' ⟶ L ⋙ inverseImage (proj P) R) (i : ℕᵒᵖ) (q : ℕ) :
    (cohomology P.V.left R q).map ((refinedPowerProjection a M').app i) ≫
        stageTrace P R hP q rfl ((refinedPowerSystem a L).obj i)
          ((refinedPowerTraceCoefficient a (proj P) L δ).app i) =
      stageTrace P R hP q rfl (L.obj i) (δ.app i) ≫
        (cohomology X R q).map ((refinedPowerProjection a L).app i) := by
  have h := (inverseImageTrace P R hP q).naturality ((refinedPowerProjection a L).app i)
  simp only [Functor.comp_map] at h
  simp only [stageTrace, inverseImageCongr_refl, Iso.refl_hom, NatTrans.id_app,
    Category.comp_id, Category.assoc]
  rw [← (cohomology P.V.left R q).map_comp_assoc, projection_refinedPowerTraceCoefficient,
    Functor.map_comp, Category.assoc, h]

end Langlands.Geometry.EtalePowerReduction
