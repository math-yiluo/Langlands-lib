import Langlands.CategoryTheory.GroupoidPresentation
import Mathlib.CategoryTheory.HomCongr
import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-! # Computing weighted cardinality from a finite family -/

open CategoryTheory
open scoped Classical

namespace Langlands.GroupoidCardinality

universe v u t

/-- Each index in the class of the source contributes one copy of the automorphism group. -/
private theorem card_arrowsTo {C : Type u} [Category.{v} C] [IsGroupoid C]
    {I : Type t} [Fintype I] (r : I → C) (i : I) [∀ j, Finite (r i ⟶ r j)]
    (s : Skeleton C) (hi : toSkeleton (r i) = s) :
    Nat.card (ArrowsTo r (r i)) =
      (Finset.univ.filter fun j => toSkeleton (r j) = s).card *
        Nat.card ((fromSkeleton C).obj s ⟶ (fromSkeleton C).obj s) := by
  let x := (fromSkeleton C).obj s
  obtain ⟨ei⟩ := toSkeleton_eq_iff.mp hi
  calc
    Nat.card (ArrowsTo r (r i)) = ∑ j, Nat.card (r i ⟶ r j) := Nat.card_sigma
    _ = ∑ j, if toSkeleton (r j) = s then Nat.card (x ⟶ x) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      split
      · rename_i hj
        obtain ⟨ej⟩ := toSkeleton_eq_iff.mp hj
        exact Nat.card_congr (ei.homCongr ej)
      · rename_i hj
        have : IsEmpty (r i ⟶ r j) :=
          ⟨fun f => hj ((congr_toSkeleton_of_iso (asIso f)).symm.trans hi)⟩
        exact Nat.card_of_isEmpty
    _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

/-- The finite family formula for groupoid cardinality and its compatibility with field maps. -/
theorem presentation : PresentationStatement := by
  constructor
  · intro C _ _ I _ r cover finiteArrows
    let q : I → Skeleton C := fun i => toSkeleton (r i)
    have surj : Function.Surjective q := by
      intro s
      obtain ⟨i, ⟨e⟩⟩ := cover ((fromSkeleton C).obj s)
      exact ⟨i, toSkeleton_eq_iff.mpr ⟨e.symm⟩⟩
    have homFinite (i j : I) : Finite (r i ⟶ r j) := by
      have := finiteArrows i
      exact Finite.of_injective _ (sigma_mk_injective (β := fun k => r i ⟶ r k) (i := j))
    have h : IsFinite C := by
      refine ⟨inferInstance, Finite.of_surjective q surj, fun x => ?_⟩
      obtain ⟨i, ⟨e⟩⟩ := cover x
      exact Finite.of_injective _ (e.homCongr e).injective
    refine ⟨h, ?_⟩
    intro K _ _ a
    have := h.classes
    let _ := Fintype.ofFinite (Skeleton C)
    rw [← Finset.sum_fiberwise Finset.univ q]
    unfold weightedCard
    refine Finset.sum_congr rfl fun s _ => ?_
    let x := (fromSkeleton C).obj s
    let J := Finset.univ.filter fun i => q i = s
    have hJ : (J.card : K) ≠ 0 := by
      obtain ⟨i, hi⟩ := surj s
      exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, hi⟩⟩).ne'
    symm
    calc
      _ = ∑ _i ∈ J, a.val x / ((J.card : K) * Nat.card (x ⟶ x)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have his : toSkeleton (r i) = s := (Finset.mem_filter.mp hi).2
        obtain ⟨e⟩ := toSkeleton_eq_iff.mp his
        rw [a.invariant e.hom, card_arrowsTo r i s his, Nat.cast_mul]
      _ = a.val x / Nat.card (x ⟶ x) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_div_mul_left _ _ hJ]
  · intro C _ h K _ L _ f a
    simp only [weightedCard, map_sum, map_div₀, map_natCast, Weight.map]

end Langlands.GroupoidCardinality
