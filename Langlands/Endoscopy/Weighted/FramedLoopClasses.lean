import Langlands.Endoscopy.Weighted.LoopOrbitCoordinates
import Langlands.Endoscopy.Weighted.TwistedActionPresentation
import Mathlib.CategoryTheory.IsomorphismClasses

/-! # Picard action on isomorphism classes of framed loop products -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LoopPresentation
open _root_.CategoryTheory
universe u v w s t r d a b
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {T : Type u} [Category.{v} T] {X : Type w} {B : Type s} {Z : Type t}
    (L : LoopPresentation.{u,v,w,s,t,r} T X B Z) (F : T ⥤ Type d)
    (U : Type a) (Q : Type b) [CommGroup Q]

/-- Isomorphism classes after adjoining a frame. -/
abbrev FramedClasses := Quotient (isIsomorphicSetoid F.Elements)

/-- A framing of the global factor. The condition on changes tests the frame
on a single loop label, before taking the quotient by loops. -/
structure Marking where
  forget : U → B
  point : U → Q
  onto : Function.Surjective point
  frame : ∀ x u, F.obj (L.pair x (forget u))
  fill : ∀ x b (m : F.obj (L.pair x b)), ∃ u,
    Nonempty (F.elementsMk (L.pair x b) m ≅ F.elementsMk (L.pair x (forget u)) (frame x u))
  glue : Z → Q
  change : ∀ x y u v z (h : L.move z x = y),
    (∃ i : L.Change z (forget u) (forget v),
      F.map (L.arrows x y (forget u) (forget v) ⟨⟨z,h⟩,i⟩) (frame x u) = frame y v) ↔
      point u = point v * glue z

namespace Marking
variable {L F U Q} (D : L.Marking F U Q)

def obj (x : X) (u : U) : F.Elements := F.elementsMk (L.pair x (D.forget u)) (D.frame x u)

def pair (x : X) (q : Q) : FramedClasses F :=
  Quotient.mk _ (D.obj x (D.onto q).choose)

theorem covers (p : F.Elements) : ∃ x u, Nonempty (p ≅ D.obj x u) := by
  obtain ⟨x,b,⟨e⟩⟩ := L.cover p.obj
  obtain ⟨u,⟨i⟩⟩ := D.fill x b (F.map e.hom p.val)
  exact ⟨x,u,⟨Functor.Elements.isoMk (y := F.elementsMk _ (F.map e.hom p.val)) e rfl ≪≫ i⟩⟩

variable [IsGroupoid T]

theorem same (x y : X) (u v : U) :
    Nonempty (D.obj x u ≅ D.obj y v) ↔ ∃ z, L.move z x = y ∧ D.point u = D.point v * D.glue z := by
  constructor
  · rintro ⟨i⟩
    obtain ⟨⟨⟨z,h⟩,j⟩,hj⟩ := (L.arrows x y (D.forget u) (D.forget v)).surjective i.hom.hom
    refine ⟨z,h,(D.change x y u v z h).mp ⟨j,?_⟩⟩
    rw [hj]
    exact i.hom.map_val
  · rintro ⟨z,h,hz⟩
    obtain ⟨j,hj⟩ := (D.change x y u v z h).mpr hz
    exact ⟨Functor.Elements.isoMk (asIso (L.arrows x y _ _ ⟨⟨z,h⟩,j⟩)) hj⟩

theorem pair_eq_iff (x y : X) (q r : Q) :
    D.pair x q = D.pair y r ↔ ∃ z, L.move z x = y ∧ q = r * D.glue z := by
  unfold pair
  rw [Quotient.eq]
  change Nonempty (_ ≅ _) ↔ _
  rw [D.same, (D.onto q).choose_spec, (D.onto r).choose_spec]

omit [IsGroupoid T] in
/-- Thinness of the framed groupoid detects equality of the entire loop
labels. This uses injectivity on arrows of the original product. -/
theorem unique (ht : ∀ p q : F.Elements, Subsingleton (p ⟶ q))
    {z z' : Z} {x : X} (he : D.glue z = D.glue z') (hx : L.move z x = L.move z' x) : z = z' := by
  obtain ⟨u,hu⟩ := D.onto (D.glue z)
  obtain ⟨v,hv⟩ := D.onto 1
  obtain ⟨i,hi⟩ := (D.change _ _ u v z hx).mpr (by rw [hu,hv,one_mul])
  obtain ⟨j,hj⟩ := (D.change x _ u v z' rfl).mpr (by rw [hu,hv,one_mul,he])
  let e := L.arrows x (L.move z' x) (D.forget u) (D.forget v)
  let f : D.obj x u ⟶ D.obj (L.move z' x) v := ⟨e ⟨⟨z,hx⟩,i⟩,hi⟩
  let g : D.obj x u ⟶ D.obj (L.move z' x) v := ⟨e ⟨⟨z',rfl⟩,j⟩,hj⟩
  have h : e ⟨⟨z,hx⟩,i⟩ = e ⟨⟨z',rfl⟩,j⟩ :=
    congrArg (fun l : D.obj x u ⟶ D.obj (L.move z' x) v => l.hom) ((ht _ _).elim f g)
  exact congrArg (fun a => a.1.val) (e.injective h)

variable [Group Z] [MulAction Z X] (hm : ∀ z x, L.move z x = z • x)

include hm in
/-- One point with trivial loop stabilizer suffices to recover the group law
on gluing from the composition of isomorphisms. -/
theorem glue_mul (x : X) (hx : Function.Injective (fun z : Z => z • x)) (z w : Z) :
    D.glue (z * w) = D.glue z * D.glue w := by
  have h₁ := (D.pair_eq_iff x (w • x) (D.glue z * D.glue w) (D.glue z)).mpr
    ⟨w,hm w x,rfl⟩
  have h₂ := (D.pair_eq_iff (w • x) (z • w • x) (D.glue z) 1).mpr
    ⟨z,hm z _,(one_mul _).symm⟩
  obtain ⟨p,hp,hq⟩ := (D.pair_eq_iff _ _ _ _).mp (h₁.trans h₂)
  rw [hm, ← mul_smul] at hp
  rw [one_mul, hx hp] at hq
  exact hq.symm

variable (hg : ∀ z w, D.glue (z * w) = D.glue z * D.glue w)

/-- The homomorphism into the rigidified group. -/
def glueHom : Z →* Q := MonoidHom.mk' D.glue hg

include hm hg in
theorem pair_point (x : X) (u : U) : D.pair x (D.point u) = Quotient.mk _ (D.obj x u) := by
  apply Quotient.sound
  exact (D.same _ _ _ _).mpr ⟨1, (hm _ _).trans (one_smul _ _), by
    rw [(D.onto (D.point u)).choose_spec, show D.glue 1 = 1 from map_one (D.glueHom hg), mul_one]⟩

include hm hg in
theorem surj (p : FramedClasses F) : ∃ x q, D.pair x q = p := by
  induction p using Quotient.inductionOn with | _ p =>
  obtain ⟨x,u,⟨i⟩⟩ := D.covers p
  exact ⟨x,D.point u,(D.pair_point hm hg _ _).trans (Quotient.sound ⟨i.symm⟩)⟩

private def translate (a : Q) (p : FramedClasses F) : FramedClasses F :=
  D.pair (D.surj hm hg p).choose (a * (D.surj hm hg p).choose_spec.choose)

private theorem translate_pair (a : Q) (x : X) (q : Q) :
    D.translate hm hg a (D.pair x q) = D.pair x (a * q) := by
  obtain ⟨z,hz,e⟩ := (D.pair_eq_iff _ _ _ _).mp
    (D.surj hm hg (D.pair x q)).choose_spec.choose_spec
  exact (D.pair_eq_iff _ _ _ _).mpr ⟨z,hz,by rw [e,mul_assoc]⟩

/-- Translation in the global Picard factor acts on the framed classes. -/
@[instance_reducible] def action : MulAction Q (FramedClasses F) where
  smul := D.translate hm hg
  one_smul p := by
    obtain ⟨x,q,rfl⟩ := D.surj hm hg p
    exact (D.translate_pair hm hg 1 x q).trans (by rw [one_mul])
  mul_smul a b p := by
    obtain ⟨x,q,rfl⟩ := D.surj hm hg p
    change D.translate hm hg (a * b) _ = D.translate hm hg a (D.translate hm hg b _)
    rw [D.translate_pair, D.translate_pair, D.translate_pair, mul_assoc]

theorem act_pair (a : Q) (x : X) (q : Q) : letI := D.action hm hg
    a • D.pair x q = D.pair x (a * q) := D.translate_pair hm hg a x q

/-- The neutral slice of the loop product presents the action on all framed
classes, including the transporter sets. -/
theorem presentation (ht : ∀ p q : F.Elements, Subsingleton (p ⟶ q)) :
    letI := D.action hm hg
    ActionPresentation (D.glueHom hg) (fun x => D.pair x 1) := by
  let _ := D.action hm hg
  constructor
  · intro g x
    rw [D.act_pair]
    exact ((D.pair_eq_iff _ _ _ _).mpr ⟨g,hm _ _,by change D.glue g * 1 = 1 * D.glue g; simp⟩).symm
  · intro p
    obtain ⟨x,q,rfl⟩ := D.surj hm hg p
    exact ⟨x,q,(D.act_pair hm hg q x 1).trans (by rw [mul_one])⟩
  · intro x y a h
    rw [D.act_pair, mul_one] at h
    obtain ⟨z,hz,e⟩ := (D.pair_eq_iff _ _ _ _).mp h
    rw [one_mul] at e
    refine ⟨z,⟨e.symm,(hm z x).symm.trans hz⟩,?_⟩
    rintro w ⟨hw,hw'⟩
    exact D.unique ht (hw.trans e) (((hm w x).trans hw').trans hz.symm)

variable {σ : Z ≃* Z} {τ : X ≃ X} {φ : Q ≃* Q} (a : ∀ g x, τ (g • x) = σ g • τ x)
    (b : ∀ g, D.glue (σ g) = φ (D.glue g))

include hm a b in
private theorem pair_map {x y : X} {q r : Q} (h : D.pair x q = D.pair y r) :
    D.pair (τ x) (φ q) = D.pair (τ y) (φ r) := by
  obtain ⟨z,hz,hq⟩ := (D.pair_eq_iff _ _ _ _).mp h
  rw [hm] at hz
  exact (D.pair_eq_iff _ _ _ _).mpr ⟨σ z, by rw [hm, ← a, hz], by rw [hq,map_mul,b]⟩

private def image (τ : X ≃ X) (φ : Q ≃* Q) (p : FramedClasses F) : FramedClasses F :=
  D.pair (τ (D.surj hm hg p).choose) (φ (D.surj hm hg p).choose_spec.choose)

include a b in
private theorem image_pair (x : X) (q : Q) :
    D.image hm hg τ φ (D.pair x q) = D.pair (τ x) (φ q) :=
  D.pair_map hm a b (D.surj hm hg (D.pair x q)).choose_spec.choose_spec

private theorem inv_action (a : ∀ g x, τ (g • x) = σ g • τ x) (g : Z) (x : X) :
    τ.symm (g • x) = σ.symm g • τ.symm x := by
  apply τ.injective
  rw [Equiv.apply_symm_apply, a, MulEquiv.apply_symm_apply, Equiv.apply_symm_apply]

omit [IsGroupoid T] [MulAction Z X] in
include b in
private theorem inv_glue (g : Z) : D.glue (σ.symm g) = φ.symm (D.glue g) := by
  apply φ.injective
  rw [← b, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

/-- Frobenius in product coordinates descends to the framed classes. -/
def frobenius (a : ∀ g x, τ (g • x) = σ g • τ x) (b : ∀ g, D.glue (σ g) = φ (D.glue g)) :
    FramedClasses F ≃ FramedClasses F where
  toFun := D.image hm hg τ φ
  invFun := D.image hm hg τ.symm φ.symm
  left_inv p := by
    obtain ⟨x,q,rfl⟩ := D.surj hm hg p
    rw [D.image_pair hm hg a b, D.image_pair hm hg (inv_action a) (D.inv_glue b),
      Equiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  right_inv p := by
    obtain ⟨x,q,rfl⟩ := D.surj hm hg p
    rw [D.image_pair hm hg (inv_action a) (D.inv_glue b), D.image_pair hm hg a b,
      Equiv.apply_symm_apply, MulEquiv.apply_symm_apply]

theorem frobenius_pair (x : X) (q : Q) :
    D.frobenius hm hg a b (D.pair x q) = D.pair (τ x) (φ q) := D.image_pair hm hg a b x q

theorem frobenius_smul (q : Q) (p : FramedClasses F) : letI := D.action hm hg
    D.frobenius hm hg a b (q • p) = φ q • D.frobenius hm hg a b p := by
  let _ := D.action hm hg
  obtain ⟨x,r,rfl⟩ := D.surj hm hg p
  rw [D.act_pair hm hg, D.frobenius_pair, D.frobenius_pair, D.act_pair hm hg, map_mul]

end Marking
end Langlands.Endoscopy.Weighted.LoopPresentation
