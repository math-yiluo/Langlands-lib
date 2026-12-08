import Langlands.Shimura.PEL.HarrisKottwitzUniformizerCorrespondence
import Langlands.Geometry.EtalePowerReductionOperators

/-! # Cohomological correspondence maps on the Harris uniformizer reductions -/

noncomputable section

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Functor Opposite
open Langlands.Geometry EtaleCohomologyAction EtaleDerivedSections EtaleInverseImage
  EtaleProductRingProjection EtaleTorsorTrace EtaleDerivedGlobalPullback
open Langlands.Global AdelicFunctoriality Langlands.Shimura.Coefficients

universe wX wY wA wXB wYB wB

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

variable {K : Type} [Field K] [NumberField K] {p : FinitePlace ℚ}
variable (l : FinitePlacesAbove K p) {X Y : Scheme.{0}} (f : Y ⟶ X)
variable (π : CoefficientIntegers l.1)
variable {L : ℕᵒᵖ ⥤ ModuleSheaf X (HarrisCoefficientIntegers K p)}
variable {M : ℕᵒᵖ ⥤ ModuleSheaf Y (HarrisCoefficientIntegers K p)}

local notation "A" => HarrisCoefficientIntegers K p
local notation "O" => CoefficientIntegers l.1
local notation "factors" => fun j : FinitePlacesAbove K p => CoefficientIntegers j.1
local notation "ev" => Pi.evalRingHom factors l
local notation "Ext" => ModuleCat.extendScalars ev
local notation "E[" Z "]" => sheafExtendScalars ev Z
local notation "I[" f "]" => inverseImage f A
local notation "J[" f "]" => inverseImage f O
local notation "U[" L "]" => cmHarrisUniformizerReduction l π L
local notation "pos[" i "]" => op ((i).unop + 1)

/-- Forward coefficient maps on the positive uniformizer reductions. -/
def cmHarrisUniformizerPullbackCoefficient (α : L ⋙ I[f] ⟶ M) : U[L] ⋙ J[f] ⟶ U[M] :=
  (cmHarrisUniformizerInverseImageIso l f π L).hom ≫ cmHarrisUniformizerMap l π α

theorem projection_uniformizerPullbackCoefficient (α : L ⋙ I[f] ⟶ M) (i : ℕᵒᵖ) :
    J[f].map (cmHarrisUniformizerProjection l π L i) ≫
        (cmHarrisUniformizerPullbackCoefficient l f π α).app i =
      (projectedPullbackCoefficient factors l f α).app pos[i] ≫
        cmHarrisUniformizerProjection l π M i := by
  simp only [cmHarrisUniformizerPullbackCoefficient, NatTrans.comp_app,
    projection_uniformizerInverseImageIso_assoc, projection_cmHarrisUniformizerMap,
    projectedPullbackCoefficient_app, Category.assoc]

/-- Reverse coefficient maps on the positive uniformizer reductions. -/
def cmHarrisUniformizerTraceCoefficient (δ : M ⟶ L ⋙ I[f]) : U[M] ⟶ U[L] ⋙ J[f] :=
  cmHarrisUniformizerMap l π δ ≫ (cmHarrisUniformizerInverseImageIso l f π L).inv

theorem projection_uniformizerTraceCoefficient (δ : M ⟶ L ⋙ I[f]) (i : ℕᵒᵖ) :
    cmHarrisUniformizerProjection l π M i ≫
        (cmHarrisUniformizerTraceCoefficient l f π δ).app i =
      (projectedTraceCoefficient factors l f δ).app pos[i] ≫
        J[f].map (cmHarrisUniformizerProjection l π L i) := by
  simp only [cmHarrisUniformizerTraceCoefficient, NatTrans.comp_app,
    projection_cmHarrisUniformizerMap_assoc, projection_uniformizerInverseImageIso_inv,
    projectedTraceCoefficient_app, Category.assoc]

/-- Coefficient projection on cohomology followed by cohomology of the
quotient to the uniformizer-power stage at the same positive index. -/
def cmHarrisUniformizerCohomologyStageMap (L : ℕᵒᵖ ⥤ ModuleSheaf X A) (q : ℕ) (i : ℕᵒᵖ) :
    (Ext).obj ((L ⋙ cohomology X A q).obj pos[i]) ⟶ (U[L] ⋙ cohomology X O q).obj i := by
  classical
  exact (cohomologyFactorProjectionIso factors l X q).hom.app (L.obj pos[i]) ≫
    (cohomology X O q).map (cmHarrisUniformizerProjection l π L i)

section Pullback

variable [Etale f] [HasDerivedCategory.{wX} (ModuleSheaf X (HarrisCoefficientIntegers K p))]
  [HasDerivedCategory.{wY} (ModuleSheaf Y (HarrisCoefficientIntegers K p))]
  [HasDerivedCategory.{wA} (ModuleCat (HarrisCoefficientIntegers K p))]
  [HasDerivedCategory.{wXB} (ModuleSheaf X (CoefficientIntegers l.1))]
  [HasDerivedCategory.{wYB} (ModuleSheaf Y (CoefficientIntegers l.1))]
  [HasDerivedCategory.{wB} (ModuleCat (CoefficientIntegers l.1))]

/-- The projected cohomological pullback commutes with the maps to the
positive uniformizer reductions. -/
theorem cmHarrisUniformizerCohomologyStageMap_pullback
    (α : L ⋙ I[f] ⟶ M) (i : ℕᵒᵖ) (q : ℕ) :
    (Ext).map (cohomologyPullbackWithCoefficients f A q (α.app pos[i])) ≫
        cmHarrisUniformizerCohomologyStageMap l π M q i =
      cmHarrisUniformizerCohomologyStageMap l π L q i ≫
        cohomologyPullbackWithCoefficients f O q ((cmHarrisUniformizerPullbackCoefficient l f π α).app i) := by
  classical
  unfold cmHarrisUniformizerCohomologyStageMap
  rw [← Category.assoc, cohomologyFactorProjectionIso_projectedPullbackCoefficient]
  simp only [cohomologyPullbackWithCoefficients, Category.assoc]
  rw [cohomologyPullback_naturality_assoc, ← (cohomology Y O q).map_comp,
    ← (cohomology Y O q).map_comp, projection_uniformizerPullbackCoefficient]

end Pullback

/-- The projected stage trace commutes with the maps to the positive
uniformizer reductions, with its reverse coefficient map. -/
theorem cmHarrisUniformizerCohomologyStageMap_trace
    {Γ : Type} [Group Γ] [Fintype Γ] (P : Action X.Etale Γ) (hP : IsFiniteGeometricTorsor X P)
    {M' : ℕᵒᵖ ⥤ ModuleSheaf P.V.left A} (δ : M' ⟶ L ⋙ I[proj P]) (i : ℕᵒᵖ) (q : ℕ) :
    (Ext).map (stageTrace P A hP q rfl (L.obj pos[i]) (δ.app pos[i])) ≫
        cmHarrisUniformizerCohomologyStageMap l π L q i =
      cmHarrisUniformizerCohomologyStageMap l π M' q i ≫ stageTrace P O hP q rfl (U[L].obj i)
        ((cmHarrisUniformizerTraceCoefficient l (proj P) π δ).app i) := by
  classical
  have h := (inverseImageTrace P O hP q).naturality (cmHarrisUniformizerProjection l π L i)
  simp only [Functor.comp_map, Functor.comp_obj] at h
  unfold cmHarrisUniformizerCohomologyStageMap
  rw [← Category.assoc, cohomologyFactorProjectionIso_projectedTraceCoefficient]
  simp only [stageTrace, NatTrans.id_app, inverseImageCongr_refl, Iso.refl_hom, Category.comp_id,
    Category.assoc]
  rw [← h, ← (cohomology P.V.left O q).map_comp_assoc,
    ← projection_uniformizerTraceCoefficient l (proj P) π δ i,
    (cohomology P.V.left O q).map_comp, Category.assoc]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
