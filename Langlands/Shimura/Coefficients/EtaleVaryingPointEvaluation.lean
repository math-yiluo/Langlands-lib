import Langlands.Shimura.Coefficients.EtaleFrameEvaluationDetection
import Langlands.Shimura.Coefficients.EtaleInverseImageVaryingSystem

/-! # Evaluation in compatible frames on varying finite étale torsors -/

noncomputable section

namespace Langlands.Shimura.Coefficients

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleInverseImage

universe u uI vI

set_option autoImplicit false
set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{u}} {R : Type u} [CommRing R]
variable {I : Type uI} [Category.{vI} I] {D : I ⥤ GrpCat.{u}}

local notation "Mod" => ModuleCat.{u} R
local notation "C[" X "]" => constantSheaf (Scheme.smallEtaleTopology X) Mod
local notation "E[" Q "]" => (sheafSections (Scheme.smallEtaleTopology X) Mod).obj (op Q)

variable (Y : EquivariantDiagram D X.Etale)
  (hY : ∀ i, IsFiniteGeometricTorsor X (Y.action i))
  (M : EquivariantDiagram D Mod) {Q : X.Etale}
  (b : ∀ i, Q ⟶ (Y.action i).V)
  (hb : ∀ {i j : I} (f : i ⟶ j), b i ≫ Y.obj.map f = b j)

include hb in
/-- Evaluation in compatible frames sends an associated transition to the
constant-sheaf map of the coefficient transition. -/
@[reassoc]
theorem etaleAssociatedVaryingFrameEvaluation_natural {i j : I} (f : i ⟶ j) :
    (E[Q]).map ((etaleAssociatedVaryingSystem X Y hY M).map f) ≫
        etaleAssociatedSectionEvaluation (Y.action j) (M.action j) Q (b j) =
      etaleAssociatedSectionEvaluation (Y.action i) (M.action i) Q (b i) ≫
        (E[Q]).map ((C[X]).map (M.obj.map f)) := by
  have hcomparison :
      (E[Q]).map ((etaleAssociatedComparison X Y f).app M) ≫
          etaleAssociatedSectionEvaluation (Y.action i)
            ((Action.res Mod (D.map f).hom).obj (M.action j)) Q (b i) =
        etaleAssociatedSectionEvaluation (Y.action j) (M.action j) Q (b j) := by
    change (etaleCrossCoverMap X (D.map f).hom (Y.transition f)
        (𝟙 ((Action.res Mod (D.map f).hom).obj (M.action j)))).hom.app (op Q) ≫ _ = _
    rw [etaleCrossCoverMap_sectionEvaluation]
    change etaleAssociatedSectionEvaluation (Y.action j) (M.action j) Q
        (b i ≫ Y.obj.map f) ≫ ((C[X]).map (𝟙 (M.obj.obj j))).hom.app (op Q) = _
    simp [hb f]
    exact Category.comp_id _
  rw [← hcomparison, ← Category.assoc, ← Functor.map_comp]
  change (E[Q]).map ((etaleAssociatedTransition X Y hY f).app M ≫
    (etaleAssociatedComparison X Y f).app M) ≫ _ = _
  rw [etaleAssociatedTransition_comparison]
  exact etaleAssociatedSectionEvaluation_natural (M.transition f) (b i)

/-- A compatible family of frames over a chart identifies the associated section
diagram there with the diagram of constant sections. -/
def etaleAssociatedVaryingFrameEvaluationIso :
    etaleAssociatedVaryingSystem X Y hY M ⋙ E[Q] ≅ M.obj ⋙ C[X] ⋙ E[Q] :=
  NatIso.ofComponents
    (fun i => by
      letI := etaleAssociatedSectionEvaluation_isIso (Y.action i) (hY i) (M.action i) (b i)
      exact asIso (etaleAssociatedSectionEvaluation (Y.action i) (M.action i) Q (b i)))
    (fun f => etaleAssociatedVaryingFrameEvaluation_natural Y hY M b hb f)

@[simp]
theorem etaleAssociatedVaryingFrameEvaluationIso_hom_app (i : I) :
    (etaleAssociatedVaryingFrameEvaluationIso Y hY M b hb).hom.app i =
      etaleAssociatedSectionEvaluation (Y.action i) (M.action i) Q (b i) := rfl

section InverseImage

variable {Z : Scheme.{u}} (p : Z ⟶ X)

local notation "Yp" => (etaleTorsorDiagramPullback p D).obj Y
local notation "Ep" =>
  (sheafSections (Scheme.smallEtaleTopology Z) Mod).obj (op (⊤_ Z.Etale))

variable (c : ∀ i, ⊤_ Z.Etale ⟶ ((Yp).action i).V)
  (hc : ∀ {i j : I} (f : i ⟶ j), c i ≫ (Yp).obj.map f = c j)

/-- Global sections of the inverse image of the associated system identify
with constant sections using compatible frames on the base-changed torsors. -/
def inverseImageAssociatedVaryingEvaluationIso :
    etaleAssociatedVaryingSystem X Y hY M ⋙ inverseImage p R ⋙ sections Z R ≅
      M.obj ⋙ C[Z] ⋙ Ep :=
  Functor.isoWhiskerRight ((etaleAssociatedVaryingSystemInverseImage p R Y hY).app M)
      (sections Z R) ≪≫
    Functor.isoWhiskerLeft _ (sectionsIso Z R) ≪≫
    etaleAssociatedVaryingFrameEvaluationIso (Yp)
      (etaleTorsorDiagramPullback_isFiniteGeometricTorsor p D Y hY) M c hc

@[simp]
theorem inverseImageAssociatedVaryingEvaluationIso_hom_app (i : I) :
    (inverseImageAssociatedVaryingEvaluationIso Y hY M p c hc).hom.app i =
      (sectionsIso Z R).hom.app
          ((inverseImage p R).obj ((etaleAssociatedFunctor X (Y.action i)).obj (M.action i))) ≫
        inverseImageAssociatedSectionEvaluation p (Y.action i) (M.action i) (c i) := by
  let e := (inverseImageConstantAssociatedIso p R (Y.action i) (hY i)).hom.app (M.action i)
  let ev := etaleAssociatedSectionEvaluation ((Yp).action i) (M.action i) (⊤_ Z.Etale) (c i)
  change ((sections Z R).map e ≫ (sectionsIso Z R).hom.app _) ≫ ev = _
  rw [(sectionsIso Z R).hom.naturality e, Category.assoc]
  rfl

end InverseImage

end Langlands.Shimura.Coefficients
