import Langlands.Ngo.Hitchin.RigidifiedComponentsProof
import Langlands.Ngo.Hitchin.PicardProduct
import Langlands.GroupScheme.FiniteFieldTorsorPoint.PointComponentsProof

/-! # Component groups of rigidified Picard schemes on a finite-field fibre -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open Langlands.GroupScheme GaloisPoint GaloisPointComparison IdentityComponent
open Langlands.Ngo.Hitchin
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 14000
universe u

namespace PicardFibre
variable (k : Type u) [Field k]
local notation "Ω" => AlgebraicClosure k
local notation "q" => baseMap k Ω

private def onComponents {Y Z : Scheme.{u}} (b : Y ≅ Z) :
    _root_.ConnectedComponents Y ≃ _root_.ConnectedComponents Z where
  toFun := b.hom.continuous.connectedComponentsMap
  invFun := b.inv.continuous.connectedComponentsMap
  left_inv c := by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    simp only [Continuous.connectedComponentsMap_mk, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
    rfl
  right_inv c := by
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    simp only [Continuous.connectedComponentsMap_mk, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl

variable (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom]

/-- Component comparison with the coefficient field first in the pullback. -/
def swapComponents : GeometricComponents k G.toGrp ≃
    _root_.ConnectedComponents (pullback (q) G.X.hom : Scheme) :=
  onComponents (pullbackSymmetry G.X.hom (q))

omit [LocallyOfFiniteType G.X.hom] in
theorem swapComponents_point (x : geometricPoints k G) :
    swapComponents k G (geometricPointComponent k G x) =
      ConnectedComponents.mk (pullback.lift (f := (q)) (g := G.X.hom) (𝟙 _) x.left (by simp)
        (IsLocalRing.closedPoint Ω)) := by
  let b := pullbackSymmetry G.X.hom (q)
  let y := (baseChangeCoeffEquiv k Ω G.toGrp).symm x
  have he : y.left ≫ b.hom = pullback.lift (𝟙 _) x.left
      (show 𝟙 _ ≫ (q) = x.left ≫ G.X.hom by simp) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackSymmetry_hom_comp_fst, pullback.lift_fst]
      exact Over.w y
    · rw [Category.assoc, pullbackSymmetry_hom_comp_snd, pullback.lift_snd]
      exact (baseChangeCoeffEquiv_left k Ω G.toGrp y).symm.trans
        (congrArg (fun z => z.left) ((baseChangeCoeffEquiv k Ω G.toGrp).apply_symm_apply x))
  change ConnectedComponents.mk (b.hom (y.left (IsLocalRing.closedPoint Ω))) = _
  exact congrArg (fun f => ConnectedComponents.mk
    ((f : Spec (.of Ω) ⟶ pullback (q) G.X.hom) (IsLocalRing.closedPoint Ω))) he

variable {k} {B : Scheme.{u}} {s : Spec (CommRingCat.of k) ⟶ B}
    {X : Over B} {C : Over X.left} {J : CommGroupScheme C.left}
    {a : Parameter X C (Over.mk s)} {x : Over.mk s ⟶ X}
    (R : RigidifiedRepresentation X J a x)
local notation "t" => Over.mk (q)
local notation "Y" => testCurve X (Over.mk s) (t)
local notation "H" => testCentralizer X J a (t)

variable [Smooth J.X.hom] [GeometricallyConnected (markedGroup X J a x).X.hom]

/-- Forget the framing after passing from geometric points modulo the identity
component to the actual geometric components of the rigidified representation. -/
theorem forget_frame :
    ∃ e : componentGroup k R.group ≃ picardComponents (Y) (H),
      ∀ P : rigidifiedFiber X J a x (t),
        e (componentProjection k R.group (R.point P)) = picardClass (Y) (H) P.torsor := by
  obtain ⟨e, _, he, _, _⟩ := (pointComponents k R.group).2.2
  obtain ⟨f, hf⟩ := rigidifiedComponents B X (Over.mk s) C J a x R Ω (q)
  refine ⟨(e.trans (swapComponents k R.group)).trans f, fun P => ?_⟩
  rw [Equiv.trans_apply, Equiv.trans_apply, he, swapComponents_point]
  exact hf P

variable [IsAffineHom J.X.hom]
local instance testAffine : IsAffineHom (H).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ ‹IsAffineHom J.X.hom›
local instance testSmooth : Smooth (H).X.hom := centralizer_smooth X J _

/-- The component identification is a group isomorphism for the contracted
product law on the unframed Picard group. -/
theorem forget_frame_mul :
    ∃ e : componentGroup k R.group ≃* Multiplicative (picardComponents (Y) (H)),
      ∀ P : rigidifiedFiber X J a x (t),
        (e (componentProjection k R.group (R.point P))).toAdd = picardClass (Y) (H) P.torsor := by
  obtain ⟨e, he⟩ := forget_frame R
  have hm (u v : componentGroup k R.group) : e (u * v) = e u + e v := by
    obtain ⟨r, rfl⟩ := (pointComponents k R.group).1 u
    obtain ⟨l, rfl⟩ := (pointComponents k R.group).1 v
    obtain ⟨P, rfl⟩ := R.point_surjective (t) r
    obtain ⟨Q, rfl⟩ := R.point_surjective (t) l
    obtain ⟨D, hD⟩ := R.product (t) P Q
    change R.point (P.product Q D) = R.point P * R.point Q at hD
    rw [← map_mul, ← hD, he, he, he]
    exact picardClass_product (Y) (H) D
  exact ⟨{ toEquiv := e.trans Multiplicative.ofAdd, map_mul' := fun u v =>
    congrArg Multiplicative.ofAdd (hm u v) }, he⟩

/-- Forget the framing of a geometric point and take its Picard class. -/
def picardCoordinate : geometricPoints k R.group →* Multiplicative (picardComponents (Y) (H)) :=
  (forget_frame_mul R).choose.toMonoidHom.comp (componentProjection k R.group)

theorem picardCoordinate_point (P : rigidifiedFiber X J a x (t)) :
    (picardCoordinate R (R.point P)).toAdd = picardClass (Y) (H) P.torsor :=
  (forget_frame_mul R).choose_spec P

theorem picardCoordinate_surjective : Function.Surjective (picardCoordinate R) :=
  (forget_frame_mul R).choose.surjective.comp (pointComponents k R.group).1

theorem picardCoordinate_ker :
    (picardCoordinate R).ker = (neutralInclusion k R.group).range := by
  ext z
  let e := (forget_frame_mul R).choose
  change e (componentProjection k R.group z) = 1 ↔ _
  rw [← map_one e, EmbeddingLike.apply_eq_iff_eq]
  exact QuotientGroup.eq_one_iff _

/-- Change the geometric test point by a coefficient automorphism. -/
def coefficientTest (g : Gal(Ω/k)) : (t) ⟶ (t) :=
  (algSpec (.of k)).map (CommAlgCat.ofHom g.toAlgHom).op

theorem picardCoordinate_conjugate (g : Gal(Ω/k)) (P : rigidifiedFiber X J a x (t)) :
    (picardCoordinate R (GaloisPoint.conjugate k Ω R.group.toGrp g (R.point P))).toAdd =
      picardClass (Y) (H) ((rigidifiedRestrict X J a x (coefficientTest g)).obj P).torsor := by
  rw [← picardCoordinate_point R, R.point_natural]
  rfl

end PicardFibre
end Langlands.Endoscopy.Weighted
