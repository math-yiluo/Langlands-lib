import Batteries.Tactic.OpenPrivate
import Langlands.Shimura.Coefficients.EtaleVaryingPointAction

/-! # Transport of a coefficient diagram between framed points -/

noncomputable section

namespace Langlands.Shimura.Coefficients

open private constantTerminalSectionsPullback_id from Langlands.Shimura.Coefficients.EtaleVaryingPointAction

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Geometry
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage

universe u

set_option autoImplicit false
set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000

variable {X Z T : Scheme.{u}} {R : Type u} [CommRing R]

/-- Pull back a diagram of sections along a map of point sources, using the
commuting triangle to identify the resulting coefficient sheaves. -/
def pointSectionsPullbackAlong (S : ℕᵒᵖ ⥤ ModuleSheaf X R)
    (p : Z ⟶ X) (q : T ⟶ X) (g : T ⟶ Z) (hg : g ≫ p = q) :
    (S ⋙ inverseImage p R) ⋙ sections Z R ⟶ (S ⋙ inverseImage q R) ⋙ sections T R :=
  Functor.whiskerLeft (S ⋙ inverseImage p R) (sectionsPullback g R) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (Functor.whiskerLeft S (projectionInverseImageIso R p q g hg).hom)
      (sections T R)

theorem pointSectionsPullbackAlong_app (S : ℕᵒᵖ ⥤ ModuleSheaf X R)
    (p : Z ⟶ X) (q : T ⟶ X) (g : T ⟶ Z) (hg : g ≫ p = q) (i : ℕᵒᵖ) :
    (pointSectionsPullbackAlong S p q g hg).app i =
      sectionsPullbackWithCoefficients g R
        ((projectionInverseImageIso R p q g hg).hom.app (S.obj i)) := by
  simp only [pointSectionsPullbackAlong, sectionsPullbackWithCoefficients, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_inv_app,
    Category.id_comp, Functor.comp_obj]

variable {A : Type u} [CommRing A] [IsStrictlyHenselianLocalRing A]
variable {D : ℕᵒᵖ ⥤ GrpCat.{u}}

local notation "Mod" => ModuleCat.{u} R
local notation "Zₐ" => Spec (CommRingCat.of A)
local notation "C" => constantSheaf (Scheme.smallEtaleTopology Zₐ) Mod
local notation "Top" => (⊤_ Scheme.Etale Zₐ)
local notation "E" => (sheafSections (Scheme.smallEtaleTopology Zₐ) Mod).obj (op Top)

variable (Y : EquivariantDiagram D X.Etale)
  (hY : ∀ i, IsFiniteGeometricTorsor X (Y.action i))
  (M : EquivariantDiagram D Mod) (p q : Zₐ ⟶ X)

local notation "F[" x "]" => (etaleTorsorDiagramPullback x D).obj Y
local notation "S" => etaleAssociatedVaryingSystem X Y hY M

variable (b : ∀ i, Top ⟶ ((F[p]).action i).V)
  (hb : ∀ {i j : ℕᵒᵖ} (f : i ⟶ j), b i ≫ (F[p]).obj.map f = b j)
  (c : ∀ i, Top ⟶ ((F[q]).action i).V)
  (hc : ∀ {i j : ℕᵒᵖ} (f : i ⟶ j), c i ≫ (F[q]).obj.map f = c j)

/-- In the two point frames, pullback acts by a coefficient group operator
when the second frame projects to the translate of the first along the
étale map of the point source. -/
theorem pointSectionsPullbackAlong_varyingEvaluation_app
    (g : Zₐ ⟶ Zₐ) [Etale g] (hg : g ≫ p = q) (i : ℕᵒᵖ) (a : D.obj i)
    (ha : (c i).left ≫ pullback.fst (Y.action i).V.hom q =
      (terminal.from ((EtalePullback.siteMap g).obj Top)).left ≫
        (b i ≫ (((F[p]).action i).ρ a).asHom).left ≫ pullback.fst (Y.action i).V.hom p) :
    (pointSectionsPullbackAlong S p q g hg).app i ≫
        (inverseImageAssociatedModuleEvaluationIso Y hY M q c hc).hom.app i =
      (inverseImageAssociatedModuleEvaluationIso Y hY M p b hb).hom.app i ≫
        ((M.action i).ρ a).asHom := by
  let Yi := Y.action i
  let Mi := M.action i
  let b' := b i ≫ (((F[p]).action i).ρ a).asHom
  let F := (etaleAssociatedFunctor X Yi).obj Mi
  let ε := inverseImageAssociatedGlobalEvaluation Yi Mi p (b i)
  let ε' := inverseImageAssociatedGlobalEvaluation Yi Mi p b'
  let t := (strictLocalConstantTerminalSectionsIso (A := A) (R := R))
  let m := (Mi.ρ a).asHom
  have h := inverseImageAssociatedGlobalEvaluation_pullback Yi Mi p g hg b' (c i) ha
  rw [constantTerminalSectionsPullback_id] at h
  have hpoint : (pointSectionsPullbackAlong S p q g hg).app i =
      sectionsPullbackWithCoefficients g R ((projectionInverseImageIso R p q g hg).hom.app F) :=
    pointSectionsPullbackAlong_app S p q g hg i
  rw [hpoint, inverseImageAssociatedModuleEvaluationIso_hom_app,
    inverseImageAssociatedModuleEvaluationIso_hom_app, ← Category.assoc,
    h.trans (Category.comp_id ε')]
  change ε' ≫ t.inv.app Mi.V = (ε ≫ t.inv.app Mi.V) ≫ m
  have htranslate : ε' = ε ≫ (C ⋙ E).map m := by
    let B := (etaleTorsorPullbackFunctor p (D.obj i)).obj Yi
    let bi : Top ⟶ B.V := b i
    simp only [ε', ε, inverseImageAssociatedGlobalEvaluation,
      inverseImageAssociatedSectionEvaluation, Category.assoc]
    exact congrArg (fun v => (sectionsIso Zₐ R).hom.app ((inverseImage p R).obj F) ≫
      ((inverseImageConstantAssociatedMap p R Yi).app Mi).hom.app (op Top) ≫ v)
      (etaleAssociatedSectionEvaluation_translate B Mi bi a)
  rw [htranslate, Category.assoc, Category.assoc]
  exact congrArg (ε ≫ ·) (t.inv.naturality m)

end Langlands.Shimura.Coefficients
