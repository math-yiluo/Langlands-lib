import Langlands.Ngo.Hitchin.DiscCentreChart
import Langlands.Ngo.Hitchin.TameSheetCentre.Constants
import Langlands.Ngo.Hitchin.TameSheetCentre.OuterDisc
import Langlands.GroupScheme.Descent.Data
import Langlands.GroupScheme.IdentityComponentRationalTransport

/-! # Applying the disc property on a single splitting sheet -/

noncomputable section
universe u w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.IdentityComponent Langlands.GroupScheme.Descent
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open scoped CategoryTheory.MonObj HenselianComponents

namespace Langlands.Ngo.Hitchin
open Local
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

section Reduction
variable {R F : Type u} [CommRing R] [Field F] [Algebra R F]

private theorem sheet_surjective_of_iso {H J : GroupScheme (Spec (.of R))}
    [Smooth H.X.hom] [IsAffineHom H.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
    (i : H ≅ J) {L : Type*} (sec : L → rationalPoints H)
    (hs : Function.Surjective (reductionComponent F H ∘ sec)) :
    Function.Surjective (reductionComponent F J ∘ fun ψ => sec ψ ≫ i.hom.hom.hom) := by
  let b := Spec.algebraMap R F
  let e := rationalComponentEquiv ((baseChange b).mapIso i)
  intro y
  obtain ⟨ψ, hψ⟩ := hs (e.symm y)
  refine ⟨ψ, Eq.trans ?_ ((congrArg e hψ).trans (e.apply_symm_apply y))⟩
  exact congrArg (rationalComponentProjection ((baseChange b).obj J))
    (baseChangeSectionHom_naturality b i.hom (sec ψ))
end Reduction

section Comparison
variable {S Y : Scheme.{u}} (p : Y ⟶ S) (J : GroupScheme S)
    {A : Type u} [CommRing A] (b : Spec (.of A) ⟶ Y) {V : Over Y} (i : V ⟶ Over.mk b)

private def sheetOverArc : (Over.map p).obj V ⟶ Over.mk (b ≫ p) :=
  Over.homMk i.left (by
    change i.left ≫ b ≫ p = V.hom ≫ p
    rw [← Category.assoc, show i.left ≫ b = V.hom from Over.w i])

private theorem sheet_section_comparison (x : rationalPoints ((baseChange (b ≫ p)).obj J)) :
    baseChangePointsEquiv p J V (i ≫ baseChangeBasePointsEquiv b ((baseChange p).obj J)
      (x ≫ (pullbackComparison p b (b ≫ p) rfl J).inv.hom.hom)) =
      sheetOverArc p b i ≫ baseChangeBasePointsEquiv (b ≫ p) J x := by
  apply Over.OverMorphism.ext
  change (i ≫ baseChangeBasePointsEquiv b ((baseChange p).obj J)
    (x ≫ (pullbackComparison p b (b ≫ p) rfl J).inv.hom.hom)).left ≫ pullback.fst J.X.hom p = _
  rw [Over.comp_left, baseChangeBasePointsEquiv_left, Over.comp_left,
    Over.comp_left, baseChangeBasePointsEquiv_left]
  simp only [Category.assoc, pullbackComparison_inv_fst, sheetOverArc, Over.homMk_left]
end Comparison

variable {B : Scheme.{u}} {X : Over B} {C T P : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {J : CommGroupScheme C.left}
  {k F : Type u} [Field k] [IsAlgClosed k] [Field F]
  [Algebra (PowerSeries k) F] [Algebra (LaurentSeries k) F]
  [IsScalarTower (PowerSeries k) (LaurentSeries k) F]
  {s : Spec (.of k) ⟶ B} {a : Parameter X C (Over.mk s)}
  (R : BasedDatum.{w,u,u}) (H : RegularTorusChart rs π P J R.X)

local notation "O" => PowerSeries k
local notation "t" => Spec.algebraMap (PowerSeries k) F
local notation "pr" => Spec.map (CommRingCat.ofHom (PowerSeries.C : k →+* PowerSeries k))

omit [IsAlgClosed k] in
private lemma disc_base_square (b : Spec (.of O) ⟶ (family X (Over.mk s)).left)
    (hb : b ≫ projection X (Over.mk s) = pr) :
    ((b ≫ a.left) ≫ C.hom) ≫ X.hom = pr ≫ s := by
  have he : (family X (Over.mk s)).hom ≫ X.hom = projection X (Over.mk s) ≫ s :=
    pullback.condition.symm
  rw [Category.assoc b, Over.w a, Category.assoc, he, ← Category.assoc, hb]

/-- Evaluate one family meeting all rational components in the specified regular frame. -/
lemma RegularTorusChart.sheetCentre [Etale P.hom] [IsFinite P.hom]
    (hc : H.HasDiscCentre R) (b : Spec (.of O) ⟶ (family X (Over.mk s)).left)
    (hb : b ≫ projection X (Over.mk s) = pr)
    (r : RegularTorusFrame rs π P ((Over.map a.left).obj (Over.mk (t ≫ b))))
    (g : R.datum.weylGroup) (σ : F ≃ₐ[LaurentSeries k] F) :
    letI := discResidue k
    let G := (baseChange b).obj (centralizer X J a).toGrp
    ∀ [Smooth G.X.hom] [IsAffineHom G.X.hom],
    ∃ sec : (Multiplicative (R.X ⧸ Q R) →* kˣ) → rationalPoints G,
      Function.Surjective (reductionComponent k G ∘ sec) ∧
      ∀ ψ, (Units.map (Scheme.ΓSpecIso (.of F)).hom.hom.toMonoidHom).comp
        (H.chart X a (Over.mk (t ≫ b)) r
          ((Over.homMk t rfl : Over.mk (t ≫ b) ⟶ Over.mk b) ≫
            baseChangeBasePointsEquiv b (centralizer X J a).toGrp (sec ψ))) =
        (tameCentre R g σ ψ).val := by
  let := discResidue k
  intro G hsm haf
  let V := Over.mk (t ≫ b)
  let i : V ⟶ Over.mk b := Over.homMk t rfl
  let j := sheetOverArc a.left b i
  have hr : r.w ≫ P.hom = t ≫ (b ≫ a.left) ≫ C.hom := by
    rw [r.outer]
    change ((t ≫ b) ≫ a.left) ≫ C.hom = _
    simp only [Category.assoc]
  obtain ⟨w, hw, hwr⟩ := extend_outer_disc P.hom ((b ≫ a.left) ≫ C.hom) t r.w hr
  let e := pullbackComparison a.left b (b ≫ a.left) rfl J.toGrp
  let _ : Smooth ((baseChange b).obj ((baseChange a.left).obj J.toGrp)).X.hom := hsm
  let _ : IsAffineHom ((baseChange b).obj ((baseChange a.left).obj J.toGrp)).X.hom := haf
  have : IsIso e.inv.hom.hom := (Grp.forget _).map_isIso e.inv
  have : IsIso e.inv.hom.hom.left := (Over.forget _).map_isIso e.inv.hom.hom
  have hG : Smooth ((baseChange (b ≫ a.left)).obj J.toGrp).X.hom ∧
      IsAffineHom ((baseChange (b ≫ a.left)).obj J.toGrp).X.hom := by
    rw [← Over.w e.inv.hom.hom]
    exact ⟨inferInstance, inferInstance⟩
  obtain ⟨_, _⟩ := hG
  obtain ⟨sec, hs, he⟩ := hc s (b ≫ a.left) w (disc_base_square (a := a) b hb) hw
  refine ⟨fun ψ => sec ψ ≫ e.inv.hom.hom, sheet_surjective_of_iso e.symm sec hs, ?_⟩
  intro ψ
  apply discTameCentre
  intro m
  let _ : IsAffine ((Over.map a.left).obj V).left := inferInstanceAs (IsAffine (Spec (.of F)))
  exact (congrArg (fun z => H.ev r z (.ofAdd m))
    (sheet_section_comparison a.left J.toGrp b i (sec ψ))).trans (he ψ j r hwr m)

end Langlands.Ngo.Hitchin
