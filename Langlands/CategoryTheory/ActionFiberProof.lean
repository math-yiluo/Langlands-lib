import Langlands.CategoryTheory.ActionFiber
import Langlands.CategoryTheory.GroupoidPresentationProof
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Counting all lifts over a skeleton of an action groupoid -/

open CategoryTheory

namespace Langlands.GroupoidCardinality

universe u v i j w

variable {P : Type u} [Group P] {Q : Type v} [Group Q] {X : Type i} [MulAction P X]
  {Y : Type j} [MulAction Q Y] (π : P →* Q) (f : X → Y)

private noncomputable abbrev repY (s : Skeleton (ActionCategory Q Y)) :=
  (fromSkeleton (ActionCategory Q Y)).obj s

private abbrev LiftFamily (Q : Type v) [Group Q] [MulAction Q Y] :=
  Σ s : Skeleton (ActionCategory Q Y), {x : X // f x = (repY s).back}

private def lifted (P : Type u) [Group P] [MulAction P X] (z : LiftFamily f Q) :
    ActionCategory P X := ActionCategory.objEquiv P X z.2.val

private lemma sameIndex (z t : LiftFamily f Q) (p : P) (hf : ∀ p x, f (p • x) = π p • f x)
    (hp : p • z.2.val = t.2.val) : z.1 = t.1 := by
  have h : π p • (repY z.1).back = (repY t.1).back := by
    rw [← z.2.property, ← t.2.property, ← hf, hp]
  let a : repY z.1 ⟶ repY t.1 := ⟨π p, h⟩
  exact (toSkeleton_fromSkeleton_obj z.1).symm.trans (toSkeleton_eq_iff.mpr ⟨asIso a⟩)

private lemma homHEq {I : Type*} (r : I → ActionCategory P X) {x : ActionCategory P X}
    {i j : I} (e : i = j) (a : x ⟶ r i) (b : x ⟶ r j) (h : a.hom = b.hom) : HEq a b := by
  subst j
  exact heq_of_eq (Functor.Elements.hom_ext h)

private lemma allLifts (hπ : Function.Surjective π) (hf : ∀ p x, f (p • x) = π p • f x)
    (z : LiftFamily f Q) :
    Nonempty ((π.ker × (repY z.1 ⟶ repY z.1)) ≃
      ArrowsTo (lifted (Q := Q) f P) (lifted (Q := Q) f P z)) := by
  choose t ht using hπ
  let label (a : π.ker × (repY z.1 ⟶ repY z.1)) : P := a.1.val * t a.2.hom
  have hlabel (a) : π (label a) = a.2.hom := by
    unfold label
    rw [map_mul, MonoidHom.mem_ker.mp a.1.property, one_mul, ht]
  have hfix (a) : f (label a • z.2.val) = (repY z.1).back := by
    rw [hf, z.2.property, hlabel]
    exact a.2.map_val
  let g : (π.ker × (repY z.1 ⟶ repY z.1)) →
      ArrowsTo (lifted (Q := Q) f P) (lifted (Q := Q) f P z) :=
    fun a => ⟨⟨z.1, label a • z.2.val, hfix a⟩, ⟨label a, rfl⟩⟩
  refine ⟨Equiv.ofBijective g ⟨?_, ?_⟩⟩
  · intro a b h
    have he : label a = label b := congrArg (fun v => v.2.hom) h
    have h2 : a.2 = b.2 := Functor.Elements.hom_ext (by rw [← hlabel, ← hlabel, he])
    change a.1.val * t a.2.hom = b.1.val * t b.2.hom at he
    rw [h2] at he
    exact Prod.ext (Subtype.ext (mul_right_cancel he)) h2
  · rintro ⟨⟨s, x⟩, b⟩
    have hs : z.1 = s := sameIndex π f z ⟨s, x⟩ b.hom hf b.map_val
    subst s
    have hb : b.hom • z.2.val = x.val := b.map_val
    let a : repY z.1 ⟶ repY z.1 := ⟨π b.hom, by
      change π b.hom • (repY z.1).back = _
      rw [← z.2.property, ← hf, hb, x.property]
      rfl⟩
    let k : π.ker := ⟨b.hom * (t a.hom)⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, ht]
      exact mul_inv_cancel _⟩
    have he : label (k, a) = b.hom := inv_mul_cancel_right _ _
    refine ⟨(k, a), ?_⟩
    have hex : (⟨label (k, a) • z.2.val, hfix (k, a)⟩ : {x : X // f x = (repY z.1).back}) = x :=
      Subtype.ext ((congrArg (fun r : P => r • z.2.val) he).trans hb)
    have hi : (g (k, a)).1 = (⟨z.1, x⟩ : LiftFamily f Q) := congrArg (Sigma.mk z.1) hex
    exact Sigma.ext hi (homHEq (lifted (Q := Q) f P) hi _ b he)

/-- Count all lifts of each orbit representative with the multiplicity of the kernel. -/
theorem actionFiber : ActionFiberStatement.{u, v, i, j, w} := by
  classical
  intro P _ Q _ π hπ _ X _ Y _ f _ hf h
  let _ := h.classes
  let _ := Fintype.ofFinite (Skeleton (ActionCategory Q Y))
  have cover (a : ActionCategory P X) :
      ∃ z : LiftFamily f Q, Nonempty (a ≅ lifted (Q := Q) f P z) := by
    let y := ActionCategory.objEquiv Q Y (f a.back)
    let e := (fromSkeletonToSkeletonIso y).symm
    obtain ⟨p, hp⟩ := hπ e.hom.hom
    have hfix : f (p • a.back) = (repY (toSkeleton y)).back := by
      rw [hf, hp]
      exact e.hom.map_val
    exact ⟨⟨toSkeleton y, p • a.back, hfix⟩, ⟨asIso (⟨p, rfl⟩ : a ⟶ _)⟩⟩
  have hfin (z : LiftFamily f Q) :
      Finite (ArrowsTo (lifted (Q := Q) f P) (lifted (Q := Q) f P z)) := by
    have := h.automorphisms (repY z.1)
    exact Finite.of_equiv _ (allLifts π f hπ hf z).some
  obtain ⟨h', hsum⟩ := (presentation.{u, i, max i j, w, 0}).1 _ _ (lifted (Q := Q) f P) cover hfin
  refine ⟨h', ?_⟩
  intro K _ _ a b hab
  rw [hsum K a, Fintype.sum_sigma]
  unfold weightedCard
  refine Finset.sum_congr rfl fun s _ => ?_
  have hn : (Nat.card π.ker : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let d := Nat.card (repY s ⟶ repY s)
  calc
    _ = ∑ x : {x : X // f x = (repY s).back},
        a.val (ActionCategory.objEquiv P X x.val) / ((Nat.card π.ker : K) * (d : K)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Nat.card_congr (allLifts π f hπ hf ⟨s, x⟩).some, Nat.card_prod, Nat.cast_mul]
      rfl
    _ = _ := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, hab]
      rw [← div_eq_mul_inv, mul_div_mul_left _ _ hn, ← div_eq_mul_inv]
      exact congrArg (fun z => b.val z / (d : K))
        ((ActionCategory.objEquiv Q Y).apply_symm_apply (repY s))

end Langlands.GroupoidCardinality
