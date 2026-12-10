import Langlands.Shimura.Coefficients.EtaleVaryingPointAction
import Langlands.Geometry.EtaleFrobeniusOperatorTransport

/-! # Evaluation in frames obtained from lifts of a scheme point -/

noncomputable section

namespace Langlands.Shimura.Coefficients

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Geometry
open EtaleDerivedSections EtaleInverseImage EtaleFrobeniusCorrespondenceLefschetz

universe u

set_option autoImplicit false
set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000

section SchemeLift

variable {X Z : Scheme.{u}} (p : Z ⟶ X)

/-- A scheme lift of `p` gives a frame on the terminal étale chart of `Z`. -/
def etalePointFrameOfLift (V : X.Etale) (l : Z ⟶ V.left) (hl : l ≫ V.hom = p) :
    (⊤_ Z.Etale) ⟶ (etaleObjectPullback p).obj V :=
  MorphismProperty.Over.homMk
    (pullback.lift ((⊤_ Z.Etale).hom ≫ l) (⊤_ Z.Etale).hom
      (by rw [Category.assoc, hl]))
    (pullback.lift_snd _ _ _)

@[reassoc (attr := simp)]
theorem etalePointFrameOfLift_fst (V : X.Etale) (l : Z ⟶ V.left)
    (hl : l ≫ V.hom = p) :
    (etalePointFrameOfLift p V l hl).left ≫ pullback.fst V.hom p =
      (⊤_ Z.Etale).hom ≫ l :=
  pullback.lift_fst _ _ _

theorem etalePointFrameOfLift_comp {V W : X.Etale} (a : V ⟶ W) (l : Z ⟶ V.left)
    (hl : l ≫ V.hom = p) (m : Z ⟶ W.left) (hm : m ≫ W.hom = p)
    (ha : l ≫ a.left = m) :
    etalePointFrameOfLift p V l hl ≫ (etaleObjectPullback p).map a =
      etalePointFrameOfLift p W m hm := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · change ((etalePointFrameOfLift p V l hl).left ≫ ((etaleObjectPullback p).map a).left) ≫
        pullback.fst W.hom p = _
    rw [Category.assoc, etaleObjectPullback_map_fst, etalePointFrameOfLift_fst_assoc,
      etalePointFrameOfLift_fst, ha]
  · exact (etalePointFrameOfLift p V l hl ≫ (etaleObjectPullback p).map a).w.trans
      (etalePointFrameOfLift p W m hm).w.symm

variable {D : ℕᵒᵖ ⥤ GrpCat.{u}} (Y : EquivariantDiagram D X.Etale)
  (l : ∀ i, Z ⟶ (Y.action i).V.left) (hl : ∀ i, l i ≫ (Y.action i).V.hom = p)

local notation "Fp" => (etaleTorsorDiagramPullback p D).obj Y
local notation "b" => fun i => etalePointFrameOfLift p (Y.action i).V (l i) (hl i)

theorem etalePointFramesOfLifts_naturality
    (hCompat : ∀ {i j : ℕᵒᵖ} (f : i ⟶ j), l i ≫ (Y.obj.map f).left = l j)
    {i j : ℕᵒᵖ} (f : i ⟶ j) :
    (b) i ≫ (Fp).obj.map f = (b) j :=
  etalePointFrameOfLift_comp p (Y.obj.map f) (l i) (hl i) (l j) (hl j) (hCompat f)

end SchemeLift

section Coefficients

variable {X : Scheme.{u}} {A R : Type u} [CommRing A] [CommRing R]
  [IsStrictlyHenselianLocalRing A]

local notation "Z" => Spec (CommRingCat.of A)
local notation "Top" => (⊤_ Scheme.Etale Z)
local notation "Mod" => ModuleCat.{u} R

variable {D : ℕᵒᵖ ⥤ GrpCat.{u}} (Y : EquivariantDiagram D X.Etale)
  (hY : ∀ i, IsFiniteGeometricTorsor X (Y.action i))
  (M : EquivariantDiagram D Mod) (p : Z ⟶ X)
  (l : ∀ i, Z ⟶ (Y.action i).V.left) (hl : ∀ i, l i ≫ (Y.action i).V.hom = p)
  (hCompat : ∀ {i j : ℕᵒᵖ} (f : i ⟶ j), l i ≫ (Y.obj.map f).left = l j)

local notation "b" => fun i => etalePointFrameOfLift p (Y.action i).V (l i) (hl i)
local notation "S" => etaleAssociatedVaryingSystem X Y hY M
local notation "ev" => inverseImageAssociatedModuleEvaluationIso Y hY M p (b)
  (etalePointFramesOfLifts_naturality p Y l hl hCompat)

/-- A deck relation on scheme lifts computes the point action at that stage. -/
theorem pointSectionsPullback_liftEvaluation_app
    (g : Z ⟶ Z) [Etale g] (hg : g ≫ p = p) (i : ℕᵒᵖ) (a : D.obj i)
    (ha : g ≫ l i ≫ ((Y.action i).ρ a).asHom.left = l i) :
    (pointSectionsPullback (S) p g hg).app i ≫ (ev).hom.app i =
      (ev).hom.app i ≫ ((M.action i).ρ a).asHom := by
  apply pointSectionsPullback_varyingEvaluation_app Y hY M p (b)
    (etalePointFramesOfLifts_naturality p Y l hl hCompat) g hg i a
  let δ := terminal.from ((EtalePullback.siteMap g).obj Top)
  have hδ : δ.left ≫ (Top).hom = (Top).hom ≫ g := δ.w
  let Yi := (etaleTorsorPullbackFunctor p (D.obj i)).obj (Y.action i)
  change ((b) i).left ≫ pullback.fst (Y.action i).V.hom p =
    δ.left ≫ (((b) i).left ≫ (Yi.ρ a).asHom.left) ≫
      pullback.fst (Y.action i).V.hom p
  rw [etalePointFrameOfLift_fst, Category.assoc, etaleTorsorPullbackFunctor_ρ_fst,
    etalePointFrameOfLift_fst_assoc, ← Category.assoc δ.left (Top).hom, hδ, Category.assoc, ha]

/-- Compatible deck elements act on the whole coefficient diagram. -/
def coefficientDiagramDeckEndomorphism (a : ∀ i, D.obj i)
    (hA : ∀ {i j : ℕᵒᵖ} (f : i ⟶ j), (D.map f).hom (a i) = a j) : M.obj ⟶ M.obj where
  app i := ((M.action i).ρ (a i)).asHom
  naturality {i j} f := by
    change M.obj.map f ≫ (M.ρ j (a j)).asHom = (M.ρ i (a i)).asHom ≫ M.obj.map f
    rw [← hA f]
    exact (M.comm f (a i)).symm

include hl hCompat in
/-- The point action and compatible deck action are conjugate on the
scalar-extended inverse limits. -/
theorem pointSectionsPullback_liftEvaluation_limit (K : Type u) [Field K] [Algebra R K]
    (g : Z ⟶ Z) [Etale g] (hg : g ≫ p = p) (a : ∀ i, D.obj i)
    (hA : ∀ {i j : ℕᵒᵖ} (f : i ⟶ j), (D.map f).hom (a i) = a j)
    (ha : ∀ i, g ≫ l i ≫ ((Y.action i).ρ (a i)).asHom.left = l i) :
    ∃ e : lambdaSpace K (((S) ⋙ inverseImage p R) ⋙ sections (Z) R) ≃ₗ[K] lambdaSpace K M.obj,
      e.toLinearMap ∘ₗ (limMap (pointSectionsPullback (S) p g hg)).hom.baseChange K =
        (limMap (coefficientDiagramDeckEndomorphism M a hA)).hom.baseChange K ∘ₗ e.toLinearMap := by
  apply EtaleFrobeniusOperatorTransport.exists_linearEquiv_conj_of_intertwines K (ev)
  apply NatTrans.ext
  funext i
  exact pointSectionsPullback_liftEvaluation_app Y hY M p l hl hCompat g hg i (a i) (ha i)

end Coefficients

end Langlands.Shimura.Coefficients
