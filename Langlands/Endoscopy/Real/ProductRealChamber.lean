import Langlands.Endoscopy.Real.ProductRealCartan

/-! # Increasing compact Cartan weights of a discrete standard sum -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization

open CM

universe w
variable {s : Shape} {D : RealData.{w} s} {x : RealSum} {k : s.I → ℕ}

namespace Cartan

abbrev Lines (s : Shape) := {i : s.I // s.kind i = .line (s.kind i).detSign}

theorem count (s : Shape) : s.NO = 2 * Fintype.card (Orthogonal s) + Fintype.card (Lines s) := by
  simp only [Shape.NO, Orthogonal, Lines, Fintype.card_subtype, Finset.card_eq_sum_ones,
    Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : s.kind i <;> simp [Shape.rank, h, Kind.rank, Kind.detSign]

/-- A regular parameter in increasing order, with a possible zero only in type D. -/
structure Chamber (s : Shape) (k : s.I → ℕ) where
  place : Position s
  weight : Index s ↪o ℕ
  plane : ∀ i, weight (place i) = k i.val / 2
  extra : ∀ j ∉ Set.range place, weight j = 0
  positive : s.NO % 2 = 1 → ∀ j, 0 < weight j

theorem Chamber.product (C : Chamber s k) (t : Coordinates s) :
    ∏ i : Orthogonal s, t (C.place i) ^ (k i.val / 2) = ∏ j, t j ^ C.weight j := by
  refine Fintype.prod_of_injective _ C.place.injective _ _ ?_ ?_
  · intro j hj
    rw [C.extra j hj, pow_zero]
  · intro i
    rw [C.plane]

end Cartan

open Cartan

theorem Discrete.lines_le_two (hx : Discrete D x k) : Fintype.card (Lines s) ≤ 2 := by
  have he := (weightModel_iff _ _ _).mp hx.weightModel
  have hinj := (realSum_nodup_iff hx.weights).mp (he ▸ hx.distinct)
  have hzero (i : Lines s) : k i.val = 0 := by
    have hw := hx.weights i.val
    rw [i.property] at hw
    exact hw
  have hd : Function.Injective fun i : Lines s => (s.kind i.val).detSign := by
    intro i j h
    apply Subtype.ext
    apply hinj
    exact Prod.ext (i.property.trans ((congrArg Kind.line h).trans j.property.symm))
      ((hzero i).trans (hzero j).symm)
  simpa only [Fintype.card_units_int] using Fintype.card_le_of_injective _ hd

theorem Discrete.halves (hx : Discrete D x k) :
    (∀ i : Orthogonal s, 0 < k i.val / 2) ∧ Function.Injective (fun i : Orthogonal s => k i.val / 2) := by
  have hw (i : Orthogonal s) : 0 < k i.val ∧ Even (k i.val) := by
    have h := hx.weights i.val
    rw [i.property] at h
    exact h
  have he (i : Orthogonal s) := (hw i).2.two_dvd
  constructor
  · intro i
    have := (hw i).1
    have := he i
    omega
  · intro i j hij
    have h := (weightModel_iff _ _ _).mp hx.weightModel
    apply Subtype.ext
    apply (realSum_nodup_iff hx.weights).mp (h ▸ hx.distinct)
    refine Prod.ext (i.property.trans j.property.symm) ?_
    change k i.val = k j.val
    change k i.val / 2 = k j.val / 2 at hij
    have := he i
    have := he j
    omega

/-- In the case of two distinct lines insert a single zero before sorting. -/
def Discrete.chamber (hx : Discrete D x k) : Chamber s k := by
  let A := Finset.univ.image fun i : Orthogonal s => k i.val / 2
  have hm (j : ℕ) : j ∈ A ↔ ∃ i : Orthogonal s, k i.val / 2 = j := by simp [A]
  have ha : A.card = Fintype.card (Orthogonal s) := by
    rw [Finset.card_image_of_injective _ hx.halves.2, Finset.card_univ]
  have hz : 0 ∉ A := by
    intro h
    obtain ⟨i, hi⟩ := (hm 0).mp h
    exact (hx.halves.1 i).ne' hi
  let B := if Fintype.card (Lines s) = 2 then insert 0 A else A
  have hc := Cartan.count s
  have hl := hx.lines_le_two
  have hb : B.card = s.NO / 2 := by
    unfold B
    split
    · rw [Finset.card_insert_of_notMem hz]; omega
    · omega
  let e := B.orderIsoOfFin hb
  have mem (i : Orthogonal s) : k i.val / 2 ∈ B := by
    have hi := (hm _).mpr ⟨i, rfl⟩
    unfold B
    split
    · exact Finset.mem_insert_of_mem hi
    · exact hi
  let p : Position s := ⟨fun i => e.symm ⟨_, mem i⟩, by
    intro i j h
    exact hx.halves.2 (congrArg Subtype.val (e.symm.injective h))⟩
  have hp (i : Orthogonal s) : (e (p i)).val = k i.val / 2 := by
    exact congrArg Subtype.val (e.apply_symm_apply ⟨_, mem i⟩)
  refine ⟨p, B.orderEmbOfFin hb, hp, ?_, ?_⟩
  · intro j hj
    change (e j).val = 0
    by_contra hne
    have hj' := (e j).property
    unfold B at hj'
    have hA : (e j).val ∈ A := by
      split at hj'
      · exact (Finset.mem_insert.mp hj').resolve_left hne
      · exact hj'
    obtain ⟨i,hi⟩ := (hm _).mp hA
    exact hj ⟨i, e.injective (Subtype.ext ((hp i).trans hi))⟩
  · intro hodd j
    have hj := (e j).property
    have hne : Fintype.card (Lines s) ≠ 2 := by omega
    change (e j).val ∈ (if Fintype.card (Lines s) = 2 then insert 0 A else A) at hj
    rw [ite_eq_right hne] at hj
    change 0 < (e j).val
    exact Nat.pos_of_ne_zero fun h => hz (h ▸ hj)

end Langlands.Endoscopy.Real.ProductGlobalization
