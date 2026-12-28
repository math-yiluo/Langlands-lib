import Langlands.Ngo.Counting.TwistedPoint
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Discrete.Basic

/-! # Truncation of an action groupoid by the degree kernel -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

namespace DegreeFibre
variable {P K M N I Λ D : Type*} [Group P] [Group K] [AddCommGroup Λ]
    [MulAction P M] [MulAction K N] [Category D]
    (ι : K →* P) (d : P →* Multiplicative Λ) (j : N → M) (t : M → Λ)

/-- An action of the degree kernel on a subset of a space with an integral height. -/
structure Restriction : Prop where
  mono : Function.Injective ι
  onto : Function.Surjective d
  kernel : ∀ p, p ∈ ι.range ↔ d p = 1
  embedding : Function.Injective j
  equivariant : ∀ g x, j (g • x) = ι g • j x
  height : ∀ p x, t (p • x) = t x + (d p).toAdd

/-- The discrete coordinate of a decomposition of the original action groupoid. -/
def label (e : ActionCategory P M ≌ Discrete I × D) (m : M) : I :=
  (e.functor.obj (ActionCategory.objEquiv P M m)).1.as

variable {ι d j t}
namespace Restriction
variable (h : Restriction ι d j t)

include h in
private theorem along {x y : ActionCategory K N} (f : x ⟶ y) :
    ι f.hom • j x.back = j y.back := by
  rw [← h.equivariant, show (f.hom : K) • x.back = y.back from f.map_val]

/-- Forget the truncation and extend the group of arrows. -/
def forget : ActionCategory K N ⥤ ActionCategory P M where
  obj x := ActionCategory.objEquiv P M (j x.back)
  map f := ⟨ι f.hom, h.along f⟩
  map_id _ := Functor.Elements.hom_ext (map_one ι)
  map_comp f g := Functor.Elements.hom_ext (map_mul ι g.hom f.hom)

include h in
private theorem same_height {x y : ActionCategory K N} (f : x ⟶ y) :
    t (j x.back) = t (j y.back) := by
  have hd := (h.kernel (ι f.hom)).mp ⟨f.hom, rfl⟩
  rw [← h.along f, h.height, hd]
  exact (add_zero _).symm

private theorem lift {x y : ActionCategory K N} (ht : t (j x.back) = t (j y.back))
    (f : h.forget.obj x ⟶ h.forget.obj y) : ∃ g : x ⟶ y, h.forget.map g = f := by
  let p : P := f.hom
  have hp : p • j x.back = j y.back := f.map_val
  have hd : d p = 1 := by
    apply Multiplicative.toAdd.injective
    apply add_left_cancel (a := t (j x.back))
    rw [← h.height, hp, ht]
    exact (add_zero _).symm
  obtain ⟨g, hg⟩ := (h.kernel p).mpr hd
  have ha : g • x.back = y.back := h.embedding (by rw [h.equivariant, hg, hp])
  exact ⟨⟨g,ha⟩, Functor.Elements.hom_ext hg⟩

variable (e : ActionCategory P M ≌ Discrete I × D) (R : I → Λ → Prop)
    (cut : ∀ m, m ∈ Set.range j ↔ R (label e m) (t m))

/-- Restricting to the kernel retains the height in addition to the old orbit label. -/
def tag (x : ActionCategory K N) : {p : I × Λ // R p.1 p.2} :=
  ⟨(label e (j x.back), t (j x.back)), (cut _).mp ⟨x.back, rfl⟩⟩

include h in
private theorem tag_eq {x y : ActionCategory K N} (f : x ⟶ y) :
    tag e R cut x = tag e R cut y :=
  Subtype.ext (Prod.ext (Discrete.eq_of_hom (e.functor.map (h.forget.map f)).1) (h.same_height f))

/-- Record the surviving label and keep the original residual coordinate. -/
def project : ActionCategory K N ⥤ Discrete {p : I × Λ // R p.1 p.2} × D where
  obj x := (Discrete.mk (tag e R cut x), (e.functor.obj (h.forget.obj x)).2)
  map f := (eqToHom (congrArg Discrete.mk (h.tag_eq e R cut f)),
    (e.functor.map (h.forget.map f)).2)
  map_id x := by
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · simp
  map_comp f g := by
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · simp

private theorem faithful : (h.project e R cut).Faithful := by
  constructor
  intro x y f g hfg
  have h₂ := congrArg Prod.snd hfg
  have he : e.functor.map (h.forget.map f) = e.functor.map (h.forget.map g) :=
    Prod.ext (Subsingleton.elim _ _) h₂
  have hf := e.functor.map_injective he
  exact Functor.Elements.hom_ext (h.mono (congrArg (fun a => a.hom) hf))

private theorem full : (h.project e R cut).Full := by
  constructor
  intro x y f
  have ht : tag e R cut x = tag e R cut y := Discrete.eq_of_hom f.1
  have hl : (e.functor.obj (h.forget.obj x)).1 = (e.functor.obj (h.forget.obj y)).1 :=
    congrArg (fun z => Discrete.mk z.val.1) ht
  let b : e.functor.obj (h.forget.obj x) ⟶ e.functor.obj (h.forget.obj y) := (eqToHom hl, f.2)
  obtain ⟨g,hg⟩ := h.lift (x := x) (y := y) (congrArg (fun z => z.val.2) ht) (e.functor.preimage b)
  refine ⟨g, Prod.ext (Subsingleton.elim _ _) ?_⟩
  change (e.functor.map (h.forget.map g)).2 = b.2
  rw [hg, e.functor.map_preimage]

private theorem ess : (h.project e R cut).EssSurj := by
  constructor
  rintro ⟨⟨⟨⟨i,l⟩,hl⟩⟩,b⟩
  let y := (Discrete.mk i,b)
  let x := e.inverse.obj y
  obtain ⟨p,hp⟩ := h.onto (Multiplicative.ofAdd (l - t x.back))
  let m := p • x.back
  have ht : t m = l := by
    change t (p • x.back) = l
    rw [h.height, hp]
    simp
  let f : ActionCategory.objEquiv P M m ⟶ x := ⟨p⁻¹, inv_smul_smul p x.back⟩
  let a := e.functor.mapIso (asIso f) ≪≫ e.counitIso.app y
  have hi : label e m = i := Discrete.eq_of_hom a.hom.1
  obtain ⟨u,hu⟩ := (cut m).mpr (by rw [hi,ht]; exact hl)
  let z := ActionCategory.objEquiv K N u
  have hm : h.forget.obj z = ActionCategory.objEquiv P M m := congrArg (ActionCategory.objEquiv P M) hu
  have htag : tag e R cut z = ⟨(i,l), hl⟩ := by
    apply Subtype.ext
    change (label e (j u), t (j u)) = (i,l)
    rw [hu,hi,ht]
  let a' := e.functor.mapIso (eqToIso hm) ≪≫ a
  exact ⟨z, ⟨(eqToIso (congrArg Discrete.mk htag)).prod ((CategoryTheory.Prod.snd _ _).mapIso a')⟩⟩

/-- The degree cut multiplies each old fibre by its set of surviving translates. -/
def equivalence : ActionCategory K N ≌ Discrete {p : I × Λ // R p.1 p.2} × D := by
  have : (h.project e R cut).IsEquivalence :=
    ⟨h.faithful e R cut, h.full e R cut, h.ess e R cut⟩
  exact (h.project e R cut).asEquivalence

theorem equivalence_label (x : N) :
    (label (h.equivalence e R cut) x).val = (label e (j x), t (j x)) := rfl

open Langlands.Ngo.Counting
variable {σ : P ≃* P} {τ : M ≃ M} {σ' : K ≃* K} {τ' : N ≃ N}
    (a : ∀ p x, τ (p • x) = σ p • τ x) (b : ∀ g y, τ' (g • y) = σ' g • τ' y)
    (hj : ∀ y, j (τ' y) = τ (j y)) (hi : ∀ g, ι (σ' g) = σ (ι g))

/-- Extend a twisted object along the inclusion of the degree kernel. -/
def extend (y : TwistedPoint σ' τ' b) : TwistedPoint σ τ a :=
  ⟨j y.point, ι y.twist, by rw [← hj, ← h.equivariant, y.fixed]⟩

include hi in
/-- The inclusion and height give a restriction for the twisted actions too. -/
theorem twisted : Restriction ι d (h.extend a b hj) (fun x => t x.point) where
  mono := h.mono
  onto := h.onto
  kernel := h.kernel
  embedding := by
    intro y z hy
    exact TwistedPoint.ext (h.embedding (congrArg TwistedPoint.point hy))
      (h.mono (congrArg TwistedPoint.twist hy))
  equivariant g y := by
    refine TwistedPoint.ext (h.equivariant g y.point) ?_
    change ι (g * y.twist * (σ' g)⁻¹) = ι g * ι y.twist * (σ (ι g))⁻¹
    rw [map_mul, map_mul, map_inv, hi]
  height p x := h.height p x.point

/-- Frobenius invariance of height forces the twisting element into the kernel,
so the point alone tests membership in the image. -/
theorem mem_extend (ht : ∀ m, t (τ m) = t m) (x : TwistedPoint σ τ a) :
    x ∈ Set.range (h.extend a b hj) ↔ x.point ∈ Set.range j := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.point, rfl⟩
  rintro ⟨y,hy⟩
  have hd : d x.twist = 1 := by
    apply Multiplicative.toAdd.injective
    apply add_left_cancel (a := t (τ x.point))
    rw [← h.height, x.fixed, ht]
    exact (add_zero _).symm
  obtain ⟨g,hg⟩ := (h.kernel x.twist).mpr hd
  have hf : g • τ' y = y := h.embedding (by rw [h.equivariant, hg, hj, hy, x.fixed])
  exact ⟨⟨y,g,hf⟩, TwistedPoint.ext hy hg⟩

include hi in
/-- The untruncated quotient and the test on underlying points determine the
twisted quotient at degree zero, with the original label and height recorded. -/
theorem twisted_equivalence (ht : ∀ m, t (τ m) = t m)
    (E : TwistedGroupoid σ τ a ≌ Discrete I × D)
    (hc : ∀ z : TwistedPoint σ τ a, z.point ∈ Set.range j ↔ R (label E z) (t z.point)) :
    ∃ E' : TwistedGroupoid σ' τ' b ≌ Discrete {p : I × Λ // R p.1 p.2} × D,
      ∀ y, (label E' y).val = (label E (h.extend a b hj y), t (j y.point)) := by
  have H := h.twisted a b hj hi
  have Hc : ∀ z, z ∈ Set.range (h.extend a b hj) ↔ R (label E z) (t z.point) :=
    fun z => (h.mem_extend a b hj ht z).trans (hc z)
  exact ⟨H.equivalence E R Hc, H.equivalence_label E R Hc⟩

end Restriction
end DegreeFibre
end Langlands.Endoscopy.Weighted
