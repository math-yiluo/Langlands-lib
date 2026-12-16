import Langlands.CategoryTheory.GroupoidCardinality
import Mathlib.CategoryTheory.HomCongr
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Weighted cardinality under equivalences, products and finite actions -/

open CategoryTheory

namespace Langlands.GroupoidCardinality

universe v v' u u' w

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {K : Type w} [Field K]

/-- A family representing each isomorphism class exactly once computes the same sum. -/
theorem weightedCard_eq_sum (h : IsFinite C) (a : Weight C K) {I : Type*} [Fintype I]
    (r : I → C) (hr : Function.Bijective fun i => toSkeleton (r i)) :
    weightedCard h a = ∑ i, a.val (r i) / (Nat.card (r i ⟶ r i) : K) := by
  let := h.classes
  let := Fintype.ofFinite (Skeleton C)
  symm
  unfold weightedCard
  refine Fintype.sum_equiv (Equiv.ofBijective _ hr) _ _ fun i => ?_
  let e := (fromSkeletonToSkeletonIso (r i)).symm
  exact congrArg₂ (fun (k : K) (n : ℕ) => k / n) (a.invariant e.hom)
    (Nat.card_congr (e.homCongr e))

theorem IsFinite.of_equivalence (e : C ≌ D) (h : IsFinite D) : IsFinite C where
  groupoid := by
    let := h.groupoid
    exact isGroupoid_of_reflects_iso e.functor
  classes := by
    let := h.classes
    exact Finite.of_equiv _ e.skeletonEquiv.symm
  automorphisms x := by
    let := h.automorphisms (e.functor.obj x)
    exact Finite.of_equiv _ e.fullyFaithfulFunctor.homEquiv.symm

theorem weightedCard_pullback (e : C ≌ D) (h : IsFinite D) (a : Weight D K) :
    weightedCard (h.of_equivalence e) (a.pullback e.functor) = weightedCard h a := by
  let := (h.of_equivalence e).classes
  let := Fintype.ofFinite (Skeleton C)
  rw [weightedCard_eq_sum h a (fun s : Skeleton C => e.functor.obj ((fromSkeleton C).obj s))
    e.skeletonEquiv.bijective]
  unfold weightedCard
  refine Fintype.sum_congr _ _ fun s => ?_
  let x := (fromSkeleton C).obj s
  exact congrArg (fun n : ℕ => a.val (e.functor.obj x) / (n : K))
    (Nat.card_congr (e.fullyFaithfulFunctor.homEquiv (X := x) (Y := x)))

private theorem prod_classes (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D] :
    Function.Bijective fun s : Skeleton C × Skeleton D =>
      toSkeleton ((fromSkeleton C).obj s.1, (fromSkeleton D).obj s.2) := by
  constructor
  · intro s t h
    let i := Skeleton.isoOfEq h
    apply Prod.ext
    · simpa only [Prod.fst_obj, toSkeleton_fromSkeleton_obj] using
        congr_toSkeleton_of_iso ((CategoryTheory.Prod.fst C D).mapIso i)
    · simpa only [Prod.snd_obj, toSkeleton_fromSkeleton_obj] using
        congr_toSkeleton_of_iso ((CategoryTheory.Prod.snd C D).mapIso i)
  · intro s
    let x := (fromSkeleton (C × D)).obj s
    refine ⟨(toSkeleton x.1, toSkeleton x.2), ?_⟩
    exact (congr_toSkeleton_of_iso ((fromSkeletonToSkeletonIso x.1).prod
      (fromSkeletonToSkeletonIso x.2))).trans (toSkeleton_fromSkeleton_obj s)

theorem IsFinite.prod (h : IsFinite C) (h' : IsFinite D) : IsFinite (C × D) where
  groupoid := by
    let := h.groupoid
    let := h'.groupoid
    infer_instance
  classes := by
    let := h.classes
    let := h'.classes
    exact Finite.of_surjective _ (prod_classes C D).surjective
  automorphisms x := by
    let := h.automorphisms x.1
    let := h'.automorphisms x.2
    exact inferInstanceAs (Finite ((x.1 ⟶ x.1) × (x.2 ⟶ x.2)))

theorem weightedCard_prod (h : IsFinite C) (h' : IsFinite D) (a : Weight C K) (b : Weight D K) :
    weightedCard (h.prod h') (a.prod b) = weightedCard h a * weightedCard h' b := by
  let := h.classes
  let := h'.classes
  let := Fintype.ofFinite (Skeleton C)
  let := Fintype.ofFinite (Skeleton D)
  rw [weightedCard_eq_sum (h.prod h') (a.prod b)
    (fun s : Skeleton C × Skeleton D => ((fromSkeleton C).obj s.1, (fromSkeleton D).obj s.2))
    (prod_classes C D), Fintype.sum_prod_type]
  unfold weightedCard
  rw [Fintype.sum_mul_sum]
  refine Fintype.sum_congr _ _ fun s => Fintype.sum_congr _ _ fun t => ?_
  let x := (fromSkeleton C).obj s
  let y := (fromSkeleton D).obj t
  change a.val x * b.val y / (Nat.card ((x ⟶ x) × (y ⟶ y)) : K) = _
  rw [Nat.card_prod, Nat.cast_mul, div_mul_div_comm]

section Action

variable (G : Type v) [Group G] (X : Type u) [MulAction G X]

private def stabilizerEquivEnd (x : ActionCategory G X) :
    MulAction.stabilizer G x.back ≃ (x ⟶ x) :=
  (ActionCategory.stabilizerIsoEnd G x.back).toEquiv.trans End.homEquiv

private theorem action_class (x : X) (s : Skeleton (ActionCategory G X)) :
    toSkeleton (ActionCategory.objEquiv G X x) = s ↔
      x ∈ MulAction.orbit G ((fromSkeleton (ActionCategory G X)).obj s).back := by
  rw [toSkeleton_eq_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨i⟩
    exact ⟨i.inv.hom, i.inv.map_val⟩
  · rintro ⟨g, hg⟩
    let f : (fromSkeleton (ActionCategory G X)).obj s ⟶ ActionCategory.objEquiv G X x :=
      Functor.Elements.homMk g hg
    exact ⟨(asIso f).symm⟩

private theorem action_card (s : Skeleton (ActionCategory G X)) :
    let y := (fromSkeleton (ActionCategory G X)).obj s
    Nat.card G = Nat.card {x : X // toSkeleton (ActionCategory.objEquiv G X x) = s} *
      Nat.card (y ⟶ y) := by
  intro y
  let e : {x : X // toSkeleton (ActionCategory.objEquiv G X x) = s} ≃ MulAction.orbit G y.back :=
    Equiv.subtypeEquivRight fun x => action_class G X x s
  rw [← Nat.card_prod]
  exact Nat.card_congr ((MulAction.orbitProdStabilizerEquivGroup G y.back).symm.trans
    (e.symm.prodCongr (stabilizerEquivEnd G X y)))

variable [Finite G] [Fintype X]

theorem IsFinite.actionCategory : IsFinite (ActionCategory G X) where
  groupoid := inferInstance
  classes := by
    let := Finite.of_equiv _ (ActionCategory.objEquiv G X)
    exact Finite.of_surjective toSkeleton (fun s => ⟨_, toSkeleton_fromSkeleton_obj s⟩)
  automorphisms x := Finite.of_equiv _ (stabilizerEquivEnd G X x)

theorem weightedCard_actionCategory [CharZero K] (a : Weight (ActionCategory G X) K) :
    weightedCard (IsFinite.actionCategory G X) a =
      (∑ x : X, a.val (ActionCategory.objEquiv G X x)) / (Nat.card G : K) := by
  classical
  let h := IsFinite.actionCategory G X
  let := h.classes
  let := Fintype.ofFinite (Skeleton (ActionCategory G X))
  let q := fun x : X => toSkeleton (ActionCategory.objEquiv G X x)
  apply (eq_div_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne')).mpr
  unfold weightedCard
  rw [Finset.sum_mul, ← Fintype.sum_fiberwise q]
  refine Fintype.sum_congr _ _ fun s => ?_
  let y := (fromSkeleton (ActionCategory G X)).obj s
  let := h.automorphisms y
  let : Nonempty (y ⟶ y) := ⟨𝟙 y⟩
  have hn : (Nat.card (y ⟶ y) : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  calc
    _ = (Fintype.card {x // q x = s} : K) * a.val y := by
      rw [action_card G X s, Nat.cast_mul, mul_left_comm, div_mul_cancel₀ _ hn,
        Nat.card_eq_fintype_card]
    _ = ∑ _ : {x // q x = s}, a.val y := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = _ := Fintype.sum_congr _ _ fun x =>
      a.invariant (toSkeleton_eq_iff.mp x.property).some.inv

end Action

/-- Equivalence invariance, the product formula and the finite action formula. -/
theorem basic : BasicStatement.{v, v', u, u', w} := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ D _ e h
    exact ⟨h.of_equivalence e, fun _ _ _ a => weightedCard_pullback e h a⟩
  · intro C _ D _ h h'
    exact ⟨h.prod h', fun _ _ _ a b => weightedCard_prod h h' a b⟩
  · intro G _ _ X _ _
    exact ⟨IsFinite.actionCategory G X, fun _ _ _ a => weightedCard_actionCategory G X a⟩

end Langlands.GroupoidCardinality
