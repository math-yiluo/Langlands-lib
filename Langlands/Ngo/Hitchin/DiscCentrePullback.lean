import Langlands.Ngo.Hitchin.DiscCentreChart
import Langlands.GroupScheme.Descent.Data
import Langlands.GroupScheme.IdentityComponentRationalTransport

/-! # Central sections and change of base in a regular torus chart -/

noncomputable section
universe u w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.GroupScheme Langlands.GroupScheme.Descent Langlands.GroupScheme.IdentityComponent
open scoped CategoryTheory.MonObj HenselianComponents

namespace Langlands.Ngo.Hitchin
open Local
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

section Reduction
variable {R F : Type u} [CommRing R] [Field F] [Algebra R F]

private theorem surjective_reduction_of_iso {H J : GroupScheme (Spec (.of R))}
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

/-- The same test map viewed over the composite arc. -/
private def overArc : (Over.map p).obj V ⟶ Over.mk (b ≫ p) :=
  Over.homMk i.left (by
    change i.left ≫ b ≫ p = V.hom ≫ p
    rw [← Category.assoc, show i.left ≫ b = V.hom from Over.w i])

/-- Projecting a transported section on a test recovers the original section
restricted along the same test over the composite. -/
private theorem section_overArc (x : rationalPoints ((baseChange (b ≫ p)).obj J)) :
    baseChangePointsEquiv p J V (i ≫ baseChangeBasePointsEquiv b ((baseChange p).obj J)
      (x ≫ (pullbackComparison p b (b ≫ p) rfl J).inv.hom.hom)) =
      overArc p b i ≫ baseChangeBasePointsEquiv (b ≫ p) J x := by
  apply Over.OverMorphism.ext
  change (i ≫ baseChangeBasePointsEquiv b ((baseChange p).obj J)
    (x ≫ (pullbackComparison p b (b ≫ p) rfl J).inv.hom.hom)).left ≫ pullback.fst J.X.hom p = _
  rw [Over.comp_left, baseChangeBasePointsEquiv_left, Over.comp_left,
    Over.comp_left, baseChangeBasePointsEquiv_left]
  simp only [Category.assoc, pullbackComparison_inv_fst, overArc, Over.homMk_left]
end Comparison

namespace RegularTorusChart
variable {B B' : Scheme.{u}} {X : Over B} {X' : Over B'}
    {C T P : Over X.left} {rs : C.left.Opens} {π : T ⟶ C} {J : CommGroupScheme C.left}
    {k : Type u} [Field k] (R : BasedDatum.{w,u,u}) (H : RegularTorusChart rs π P J R.X)
local notation "O" => PowerSeries k

/-- Transport representatives for the projected disc and outer lift through the
comparison of the composite and iterated pullbacks. -/
lemma centreAt_pullback (q : X'.left ⟶ X.left)
    (b : Spec (.of O) ⟶ ((Over.pullback q).obj C).left)
    (w : Spec (.of O) ⟶ ((Over.pullback q).obj P).left)
    [Smooth J.X.hom] [IsAffineHom J.X.hom]
    (hc : H.CentreAt R (b ≫ pullback.fst C.hom q) (w ≫ pullback.fst P.hom q)) :
    (H.pullback q).CentreAt R b w := by
  let := discResidue k
  let p := pullback.fst C.hom q
  let e := (pullbackComparison p b (b ≫ p) rfl J.toGrp).symm
  intro hsm haf
  let _ : Smooth ((baseChange b).obj ((baseChange p).obj J.toGrp)).X.hom := hsm
  let _ : IsAffineHom ((baseChange b).obj ((baseChange p).obj J.toGrp)).X.hom := haf
  let _ : Smooth ((baseChange (b ≫ p)).obj J.toGrp).X.hom :=
    inferInstanceAs (Smooth (pullback.snd J.X.hom (b ≫ p)))
  let _ : IsAffineHom ((baseChange (b ≫ p)).obj J.toGrp).X.hom :=
    inferInstanceAs (IsAffineHom (pullback.snd J.X.hom (b ≫ p)))
  obtain ⟨sec, hs, he⟩ := hc
  refine ⟨fun ψ => sec ψ ≫ e.hom.hom.hom, surjective_reduction_of_iso e sec hs, ?_⟩
  intro ψ V hv i r hr m
  let _ : IsAffine ((Over.map p).obj V).left := hv
  have hw : (r.project q).w = (overArc p b i).left ≫ w ≫ pullback.fst P.hom q := by
    change r.w ≫ _ = i.left ≫ _
    rw [hr, Category.assoc]
  exact (congrArg (fun z => H.ev (r.project q) z (.ofAdd m))
    (section_overArc p J.toGrp b i (sec ψ))).trans
      (he ψ (overArc p b i) (r.project q) hw m)

/-- A commutative square suffices to project geometric discs to the original base. -/
lemma hasDiscCentre_pullback [Smooth J.X.hom] [IsAffineHom J.X.hom]
    (q : X'.left ⟶ X.left) (u : B' ⟶ B) (hu : q ≫ X.hom = X'.hom ≫ u)
    (hc : H.HasDiscCentre R) : (H.pullback q).HasDiscCentre R := by
  intro k _ _ s b w hb hw
  apply centreAt_pullback R H q
  apply hc (s ≫ u)
  · simp only [Category.assoc, pullback.condition_assoc, hu]
    rw [← Category.assoc _ s, ← hb]
    simp only [Over.pullback_obj_hom, Category.assoc]
  · rw [Category.assoc, pullback.condition, Category.assoc, pullback.condition]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ q) hw).trans (Category.assoc _ _ _))

end RegularTorusChart
end Langlands.Ngo.Hitchin
