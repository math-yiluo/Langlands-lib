import Langlands.Geometry.EtaleFrobeniusFieldAction
import Langlands.Geometry.EtaleStrictLocalSections
import Langlands.Shimura.Coefficients.EtalePointFrameTransport
import Langlands.Shimura.Coefficients.EtaleVaryingPointEvaluation

/-! # The point action on a coefficient diagram in compatible frames -/

noncomputable section

namespace Langlands.Shimura.Coefficients

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Geometry
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage
open EtaleFrobeniusCorrespondenceLefschetz

universe u

set_option autoImplicit false
set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000

variable {X : Scheme.{u}} {A R : Type u} [CommRing A] [CommRing R]
  [IsStrictlyHenselianLocalRing A]

local notation "Mod" => ModuleCat.{u} R
local notation "Z" => Spec (CommRingCat.of A)
local notation "C" => constantSheaf (Scheme.smallEtaleTopology Z) Mod
local notation "Top" => (⊤_ Scheme.Etale Z)
local notation "E" => (sheafSections (Scheme.smallEtaleTopology Z) Mod).obj (op Top)
local notation "unit" => (constantSheafΓAdj (Scheme.smallEtaleTopology Z) Mod).unit

/-- The constant-sheaf unit followed by evaluation on the terminal étale object
is invertible on a strictly henselian local spectrum. -/
def strictLocalConstantTerminalSectionsIso : 𝟭 Mod ≅ C ⋙ E :=
  NatIso.ofComponents (fun M => by
    letI := isIso_constantSectionsUnit A M
    exact asIso ((unit).app M)) (fun f => (unit).naturality f) ≪≫
      Functor.isoWhiskerLeft C (sectionsIso Z R)

private theorem constantTerminalSectionsPullback_id (g : Z ⟶ Z) [Etale g] (M : Mod) :
    (EtalePullback.terminalSectionsMap g Mod).app ((C).obj M) ≫
        ((EtalePullback.constantPullbackIso g Mod).hom.app M).hom.app (op Top) = 𝟙 _ := by
  let e := (EtalePullback.constantPullbackIso g Mod).hom.app M
  let ι := (sectionsIso Z R).hom
  have h := congrArg (· ≫ ι.app ((C).obj M)) (unit_sectionsMap_constantPullbackIso g R M)
  simp only [Category.assoc] at h
  rw [ι.naturality e] at h
  dsimp only [ι, Functor.comp_obj] at h
  simp only [EtalePullback.sectionsMap, NatTrans.comp_app, Functor.whiskerLeft_app,
    Category.assoc, Iso.inv_hom_id_app_assoc] at h
  apply (cancel_epi ((strictLocalConstantTerminalSectionsIso (R := R) (A := A)).hom.app M)).mp
  change ((unit).app M ≫ ι.app ((C).obj M)) ≫ _ = _
  rw [Category.assoc]
  exact h.trans (Category.comp_id _).symm

variable {D : ℕᵒᵖ ⥤ GrpCat.{u}}
variable (Y : EquivariantDiagram D X.Etale)
  (hY : ∀ i, IsFiniteGeometricTorsor X (Y.action i))
  (M : EquivariantDiagram D Mod) (p : Z ⟶ X)

local notation "Fp" => (etaleTorsorDiagramPullback p D).obj Y
local notation "S" => etaleAssociatedVaryingSystem X Y hY M

variable (b : ∀ i, Top ⟶ ((Fp).action i).V)
  (hb : ∀ {i j : ℕᵒᵖ} (f : i ⟶ j), b i ≫ (Fp).obj.map f = b j)

/-- Evaluation in compatible point frames identifies the associated section
diagram on a strictly henselian local spectrum with its coefficient diagram. -/
def inverseImageAssociatedModuleEvaluationIso :
    (S ⋙ inverseImage p R) ⋙ sections Z R ≅ M.obj :=
  inverseImageAssociatedVaryingEvaluationIso Y hY M p b hb ≪≫
    Functor.isoWhiskerLeft M.obj (strictLocalConstantTerminalSectionsIso (A := A)).symm ≪≫
    M.obj.rightUnitor

@[simp]
theorem inverseImageAssociatedModuleEvaluationIso_hom_app (i : ℕᵒᵖ) :
    (inverseImageAssociatedModuleEvaluationIso Y hY M p b hb).hom.app i =
      inverseImageAssociatedGlobalEvaluation (Y.action i) (M.action i) p (b i) ≫
        (strictLocalConstantTerminalSectionsIso (A := A)).inv.app (M.obj.obj i) := by
  change (((inverseImageAssociatedVaryingEvaluationIso Y hY M p b hb).hom.app i) ≫ _) ≫
    𝟙 (M.obj.obj i) = _
  rw [Category.comp_id, inverseImageAssociatedVaryingEvaluationIso_hom_app]
  rfl

/-- In a chosen point frame, pullback acts by a coefficient group operator
when the projection of the translated frame along the point endomorphism
is the projection of the chosen frame. -/
theorem pointSectionsPullback_varyingEvaluation_app
    (g : Z ⟶ Z) [Etale g] (hg : g ≫ p = p) (i : ℕᵒᵖ) (a : D.obj i)
    (ha : (b i).left ≫ pullback.fst (Y.action i).V.hom p =
      (terminal.from ((EtalePullback.siteMap g).obj Top)).left ≫
        (b i ≫ (((Fp).action i).ρ a).asHom).left ≫ pullback.fst (Y.action i).V.hom p) :
    (pointSectionsPullback (S) p g hg).app i ≫
        (inverseImageAssociatedModuleEvaluationIso Y hY M p b hb).hom.app i =
      (inverseImageAssociatedModuleEvaluationIso Y hY M p b hb).hom.app i ≫
        ((M.action i).ρ a).asHom := by
  let Yi := Y.action i
  let Mi := M.action i
  let b' := b i ≫ (((Fp).action i).ρ a).asHom
  let F := (etaleAssociatedFunctor X Yi).obj Mi
  let ε := inverseImageAssociatedGlobalEvaluation Yi Mi p (b i)
  let ε' := inverseImageAssociatedGlobalEvaluation Yi Mi p b'
  let t := (strictLocalConstantTerminalSectionsIso (A := A) (R := R))
  let m := (Mi.ρ a).asHom
  have h := inverseImageAssociatedGlobalEvaluation_pullback Yi Mi p g hg b' (b i) ha
  rw [constantTerminalSectionsPullback_id] at h
  have hpoint : (pointSectionsPullback (S) p g hg).app i =
      sectionsPullbackWithCoefficients g R ((projectionInverseImageIso R p p g hg).hom.app F) := by
    simp only [pointSectionsPullback, sectionsPullbackWithCoefficients, NatTrans.comp_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_inv_app,
      Category.id_comp, Functor.comp_obj]
    rfl
  rw [hpoint, inverseImageAssociatedModuleEvaluationIso_hom_app, ← Category.assoc,
    h.trans (Category.comp_id ε')]
  change ε' ≫ t.inv.app Mi.V = (ε ≫ t.inv.app Mi.V) ≫ m
  have htranslate : ε' = ε ≫ (C ⋙ E).map m := by
    let B := (etaleTorsorPullbackFunctor p (D.obj i)).obj Yi
    let bi : Top ⟶ B.V := b i
    simp only [ε', ε, inverseImageAssociatedGlobalEvaluation,
      inverseImageAssociatedSectionEvaluation, Category.assoc]
    exact congrArg (fun v => (sectionsIso Z R).hom.app ((inverseImage p R).obj F) ≫
      ((inverseImageConstantAssociatedMap p R Yi).app Mi).hom.app (op Top) ≫ v)
      (etaleAssociatedSectionEvaluation_translate B Mi bi a)
  rw [htranslate, Category.assoc, Category.assoc]
  exact congrArg (ε ≫ ·) (t.inv.naturality m)

end Langlands.Shimura.Coefficients
