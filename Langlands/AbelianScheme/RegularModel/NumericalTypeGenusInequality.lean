import Langlands.AbelianScheme.RegularModel.NumericalType
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith

/-! # The genus inequality for the reduced intersection graph -/

noncomputable section

open scoped BigOperators

namespace Langlands.AbelianScheme.NumericalType

variable (T : NumericalType)

local notation "V" => Fin T.n
local notation "G" => intersectionGraph T.intersection T.symmetric
local notation "A" => T.intersection
local notation "w" => T.constantDegree

/-- The order on the components by distance from the root, with the original
index breaking ties. -/
def rootedOrderKey (r j : V) : ℕ := T.n * (G).dist r j + j.val

private theorem rootedOrderKey_lt_of_dist_lt {r i j : V} (h : (G).dist r i < (G).dist r j) :
    T.rootedOrderKey r i < T.rootedOrderKey r j := by
  calc
    T.rootedOrderKey r i < T.n * ((G).dist r i + 1) := by
      rw [rootedOrderKey, Nat.mul_succ]
      exact Nat.add_lt_add_left i.isLt _
    _ ≤ T.n * (G).dist r j := Nat.mul_le_mul_left T.n (Nat.succ_le_of_lt h)
    _ ≤ T.rootedOrderKey r j := Nat.le_add_right _ _

private theorem rootedOrderKey_injective (r : V) : Function.Injective (T.rootedOrderKey r) := by
  intro i j h
  have hd : (G).dist r i = (G).dist r j := le_antisymm
    (le_of_not_gt fun hlt ↦ (T.rootedOrderKey_lt_of_dist_lt hlt).ne h.symm)
    (le_of_not_gt fun hlt ↦ (T.rootedOrderKey_lt_of_dist_lt hlt).ne h)
  apply Fin.ext
  unfold rootedOrderKey at h
  rw [hd] at h
  exact Nat.add_left_cancel h

/-- The intersection neighbours preceding a vertex in the order rooted at `r`. -/
noncomputable def earlierNeighbors (r j : V) : Finset V := by
  classical
  exact Finset.univ.filter fun i ↦ T.rootedOrderKey r i < T.rootedOrderKey r j ∧ (G).Adj j i

theorem mem_earlierNeighbors_iff {r i j : V} : i ∈ T.earlierNeighbors r j ↔
    T.rootedOrderKey r i < T.rootedOrderKey r j ∧ (G).Adj j i := by
  classical
  simp [earlierNeighbors]

@[simp]
theorem earlierNeighbors_root (r : V) : T.earlierNeighbors r r = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have h := (T.mem_earlierNeighbors_iff.mp hi).1
  have hne : r ≠ i := (T.mem_earlierNeighbors_iff.mp hi).2.1
  have hd : (G).dist r r < (G).dist r i := by
    rw [SimpleGraph.dist_self]
    exact T.connected.pos_dist_of_ne hne
  exact (T.rootedOrderKey_lt_of_dist_lt hd).asymm h

theorem earlierNeighbors_nonempty {r i : V} (hi : i ≠ r) : (T.earlierNeighbors r i).Nonempty := by
  obtain ⟨p, hlen⟩ := T.connected.exists_walk_length_eq_dist i r
  have hpos : 0 < p.length := by rw [hlen]; exact T.connected.pos_dist_of_ne hi
  let j := p.getVert 1
  have hadj : (G).Adj i j := by simpa [j] using p.adj_getVert_succ (i := 0) hpos
  have hd : (G).dist r j < (G).dist r i := by
    rw [show (G).dist r i = (G).dist i r from SimpleGraph.dist_comm, ← hlen]
    calc
      _ ≤ ((p.drop 1).reverse).length := (G).dist_le (p.drop 1).reverse
      _ < p.length := by rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.drop_length]; omega
  exact ⟨j, T.mem_earlierNeighbors_iff.mpr ⟨T.rootedOrderKey_lt_of_dist_lt hd, hadj⟩⟩

private theorem constantDegree_le_of_adj {i j : V} (h : (G).Adj i j) : w i ≤ A i j :=
  Int.le_of_dvd h.2 (T.constantDegree_dvd i j)

private theorem one_le_intersection_of_mem_earlierNeighbors {r i j : V}
    (h : j ∈ T.earlierNeighbors r i) : 1 ≤ A i j := by
  have hn := (T.mem_earlierNeighbors_iff.mp h).2.2
  omega

private theorem sum_edge_excess_ge {r i : V} (hr : w r = 1) :
    w i - 1 ≤ ∑ j ∈ T.earlierNeighbors r i, (A i j - 1) := by
  by_cases h : i = r
  · simp [h, hr]
  · obtain ⟨j, hj⟩ := T.earlierNeighbors_nonempty h
    have hdeg := T.constantDegree_le_of_adj (T.mem_earlierNeighbors_iff.mp hj).2
    exact (sub_le_sub_right hdeg 1).trans (Finset.single_le_sum (fun t ht ↦
      sub_nonneg.mpr (T.one_le_intersection_of_mem_earlierNeighbors ht)) hj)

private theorem sum_triangular (B : V → V → ℤ) (hB : ∀ i j, B i j = B j i)
    {α : Type*} [LinearOrder α] (f : V → α) (hf : Function.Injective f) :
    (∑ i, ∑ j, B i j) = (∑ i, B i i) + 2 * ∑ i, ∑ j, if f j < f i then B i j else 0 := by
  classical
  have hswap : (∑ i, ∑ j, if f i < f j then B i j else 0) =
      ∑ i, ∑ j, if f j < f i then B i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hB j i]
  have hdecomp (i j : V) : B i j = (if i = j then B i i else 0) +
      (if f i < f j then B i j else 0) + (if f j < f i then B i j else 0) := by
    by_cases h : i = j
    · subst j
      simp
    · rcases lt_or_gt_of_ne (hf.ne h) with hlt | hgt
      · simp [h, hlt, hlt.asymm]
      · simp [h, hgt, hgt.asymm]
  calc
    (∑ i, ∑ j, B i j) =
        ∑ i, ∑ j, ((if i = j then B i i else 0) +
          (if f i < f j then B i j else 0) + (if f j < f i then B i j else 0)) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hdecomp i j
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hswap]
      ring

private theorem sum_ordered_intersections (r : V) :
    (∑ i, ∑ j, A i j) = (∑ i, A i i) + 2 * ∑ i, ∑ j ∈ T.earlierNeighbors r i, A i j := by
  classical
  rw [T.sum_triangular A (fun i j ↦ (T.symmetric.apply i j).symm) _ (T.rootedOrderKey_injective r)]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [earlierNeighbors, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : T.rootedOrderKey r j < T.rootedOrderKey r i
  · by_cases ha : (G).Adj i j
    · simp [h, ha]
    · have hne : i ≠ j := fun hij ↦ h.ne (hij ▸ rfl)
      have hz : A i j = 0 := le_antisymm (le_of_not_gt fun hp ↦ ha ⟨hne, hp⟩)
        (T.offDiagonal_nonneg i j hne)
      simp [h, ha, hz]
  · simp [h]

private theorem sum_ordered_edge_counts (r : V) :
    (∑ i, (T.earlierNeighbors r i).card) = T.edges.card := by
  classical
  let B (i j : V) : ℤ := if (G).Adj i j then 1 else 0
  have hB (i j : V) : B i j = B j i := by simp [B, SimpleGraph.adj_comm]
  have hkey := T.sum_triangular B hB _ (T.rootedOrderKey_injective r)
  have hidx := T.sum_triangular B hB (fun i ↦ i) Function.injective_id
  have hcounts (i : V) : (∑ j, if T.rootedOrderKey r j < T.rootedOrderKey r i then B i j else 0) =
      ((T.earlierNeighbors r i).card : ℤ) := by
    rw [show ((T.earlierNeighbors r i).card : ℤ) = ∑ j ∈ T.earlierNeighbors r i, (1 : ℤ) by simp,
      earlierNeighbors, Finset.sum_filter]
    simp only [B, ← ite_and]
  have hedge : (∑ i, ∑ j, if j < i then B i j else 0) = (T.edges.card : ℤ) := by
    rw [Finset.sum_comm, show (T.edges.card : ℤ) = ∑ e ∈ T.edges, (1 : ℤ) by simp,
      edges, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
    apply Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · simp [hij, B, intersectionGraph, T.symmetric.apply j i, hij.ne']
    · simp [hij]
  simp only [hcounts] at hkey
  rw [hedge] at hidx
  exact_mod_cast (show (∑ i, ((T.earlierNeighbors r i).card : ℤ)) = T.edges.card by omega)

private theorem order_card_le (r : V) : T.n ≤ 1 + T.edges.card := by
  classical
  have h : (Finset.univ.erase r).card ≤ ∑ i ∈ Finset.univ.erase r, (T.earlierNeighbors r i).card := by
    rw [show (Finset.univ.erase r).card = ∑ _ ∈ Finset.univ.erase r, (1 : ℕ) by simp]
    exact Finset.sum_le_sum fun i hi ↦
      Finset.card_pos.mpr (T.earlierNeighbors_nonempty (Finset.ne_of_mem_erase hi))
  have herase : (∑ i ∈ Finset.univ.erase r, (T.earlierNeighbors r i).card) = T.edges.card := by
    rw [← T.sum_ordered_edge_counts r, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    simp
  rw [herase] at h
  rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin] at h
  simpa only [Nat.add_comm T.edges.card 1] using Nat.sub_le_iff_le_add.mp h

/-- The contribution of a component to the difference between the reduced
arithmetic genus and the sum of the cycle rank and geometric genera. -/
noncomputable def componentGenusDifference (r : V) (q : V → ℕ) (i : V) : ℤ :=
  w i * (T.componentGenus i : ℤ) - (q i : ℤ) +
    (∑ j ∈ T.earlierNeighbors r i, (A i j - 1)) - (w i - 1)

/-- With the reduced Euler formula, the difference between the arithmetic
and geometric genus bounds is a sum of nonnegative component differences. -/
theorem reducedGenus_sub_sum_eq (r : V) (q : V → ℕ) (h : ℤ)
    (hred : 2 * (h - 1) =
      (∑ i, (2 * w i * ((T.componentGenus i : ℤ) - 1) - A i i)) + ∑ i, ∑ j, A i j) :
    h - (T.topologicalGenus : ℤ) - ∑ i, (q i : ℤ) = ∑ i, T.componentGenusDifference r q i := by
  classical
  have hcard : (T.topologicalGenus : ℤ) = 1 + (T.edges.card : ℤ) - (T.n : ℤ) := by
    rw [topologicalGenus, Nat.cast_sub (T.order_card_le r)]
    push_cast
    rfl
  have hs : (∑ i, ∑ j ∈ T.earlierNeighbors r i, (A i j - 1)) =
      (∑ i, ∑ j ∈ T.earlierNeighbors r i, A i j) - T.edges.card := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← Nat.cast_sum, T.sum_ordered_edge_counts]
  rw [T.sum_ordered_intersections r] at hred
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hred
  simp only [hcard, componentGenusDifference, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  linarith only [hred, hs]

/-- Equality in the genus inequality forces equality both in the geometric
genus comparison and in the preceding intersection sum at each vertex. -/
theorem reducedGenus_ge_and_eq (r : V) (hr : w r = 1) (q : V → ℕ)
    (hq : ∀ i, (q i : ℤ) ≤ w i * (T.componentGenus i : ℤ)) (h : ℤ)
    (hred : 2 * (h - 1) =
      (∑ i, (2 * w i * ((T.componentGenus i : ℤ) - 1) - A i i)) + ∑ i, ∑ j, A i j) :
    (T.topologicalGenus : ℤ) + ∑ i, (q i : ℤ) ≤ h ∧
      ((T.topologicalGenus : ℤ) + ∑ i, (q i : ℤ) = h →
        ∀ i, (q i : ℤ) = w i * (T.componentGenus i : ℤ) ∧
          ∑ j ∈ T.earlierNeighbors r i, (A i j - 1) = w i - 1) := by
  have hsum := T.reducedGenus_sub_sum_eq r q h hred
  have hn (i : V) : 0 ≤ T.componentGenusDifference r q i := by
    have he := T.sum_edge_excess_ge (i := i) hr
    unfold componentGenusDifference
    linarith only [hq i, he]
  have hnonneg : 0 ≤ ∑ i, T.componentGenusDifference r q i := Finset.sum_nonneg fun i _ ↦ hn i
  constructor
  · linarith only [hsum, hnonneg]
  · intro heq i
    have hz : ∑ i, T.componentGenusDifference r q i = 0 := by linarith only [heq, hsum]
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hn j)).mp hz i (Finset.mem_univ i)
    have hi := T.sum_edge_excess_ge (i := i) hr
    unfold componentGenusDifference at he
    exact ⟨by linarith only [hq i, hi, he], by linarith only [hq i, hi, he]⟩

/-- With equality in the preceding intersection sum, each preceding neighbour
meets in degree the constant-field degree of the later vertex. -/
theorem intersection_eq_of_sum_earlierNeighbors_eq {r i j : V}
    (hj : j ∈ T.earlierNeighbors r i)
    (h : ∑ t ∈ T.earlierNeighbors r i, (A i t - 1) = w i - 1) : A i j = w i := by
  have hle := Finset.single_le_sum (f := fun t ↦ A i t - 1) (fun t ht ↦
    sub_nonneg.mpr (T.one_le_intersection_of_mem_earlierNeighbors ht)) hj
  have hge := T.constantDegree_le_of_adj (T.mem_earlierNeighbors_iff.mp hj).2
  linarith only [hle, hge, h]

/-- A component of constant-field degree greater than one can have only one
preceding neighbour if its intersection sum attains the lower bound. -/
theorem earlierNeighbors_eq_singleton_of_sum_eq {r i j : V}
    (hj : j ∈ T.earlierNeighbors r i) (hw : 1 < w i)
    (h : ∑ t ∈ T.earlierNeighbors r i, (A i t - 1) = w i - 1) :
    T.earlierNeighbors r i = {j} := by
  classical
  apply Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hj)
  intro t ht
  rw [Finset.mem_singleton]
  by_contra htj
  have hsub : ({j, t} : Finset V) ⊆ T.earlierNeighbors r i := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hj
    · exact ht
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t ↦ A i t - 1) hsub
    (fun z hz _ ↦ sub_nonneg.mpr (T.one_le_intersection_of_mem_earlierNeighbors hz))
  rw [Finset.sum_pair (Ne.symm htj)] at hle
  have h₁ := T.intersection_eq_of_sum_earlierNeighbors_eq hj h
  have h₂ := T.intersection_eq_of_sum_earlierNeighbors_eq ht h
  linarith only [hle, h₁, h₂, hw, h]

/-- When all multiplicities are one, a property of the component fields
propagates from later components to earlier neighbours at equality. A last
failure would be a genus-zero leaf of self-intersection `-w`, excluded by
numerical minimality. For separability, propagation comes from the inclusion
of an earlier component's constant field into that of the later one. -/
theorem property_of_preceding_intersections_eq (r : V) (P : V → Prop)
    (hroot : P r) (hdegree : ∀ i, ¬P i → 1 < w i)
    (hgenus : ∀ i, ¬P i → T.componentGenus i = 0)
    (hdesc : ∀ i j, j ∈ T.earlierNeighbors r i → A i j = w i → P i → P j)
    (heq : ∀ i, ∑ t ∈ T.earlierNeighbors r i, (A i t - 1) = w i - 1)
    (hm : ∀ i, T.multiplicity i = 1) (hmin : T.IsMinimal) : ∀ i, P i := by
  classical
  intro i
  by_contra hi
  let S := Finset.univ.filter fun j ↦ ¬P j
  have hs : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image S (T.rootedOrderKey r) hs
  have hjP : ¬P j := (Finset.mem_filter.mp hj).2
  have hjr : j ≠ r := fun h ↦ hjP (h.symm ▸ hroot)
  have hall (t : V) (ht : (G).Adj j t) : t ∈ T.earlierNeighbors r j := by
    rcases lt_or_gt_of_ne ((T.rootedOrderKey_injective r).ne ht.1.symm) with h | h
    · exact T.mem_earlierNeighbors_iff.mpr ⟨h, ht⟩
    · have hPt : P t := by
        by_contra hPt
        exact (not_le_of_gt h) (hjmax t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPt⟩))
      have hmem : j ∈ T.earlierNeighbors r t := T.mem_earlierNeighbors_iff.mpr ⟨h, ht.symm⟩
      exact (hjP (hdesc t j hmem (T.intersection_eq_of_sum_earlierNeighbors_eq hmem (heq t)) hPt)).elim
  obtain ⟨t, ht⟩ := T.earlierNeighbors_nonempty hjr
  have hsingle := T.earlierNeighbors_eq_singleton_of_sum_eq ht (hdegree j hjP) (heq j)
  have hA := T.intersection_eq_of_sum_earlierNeighbors_eq ht (heq j)
  have hrow : ∑ v, A j v = 0 := by
    simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, hm, mul_one] using
      congrFun T.mulVec_multiplicity j
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hrow
  have hsum : ∑ u ∈ Finset.univ.erase j, A j u = A j t := by
    refine Finset.sum_eq_single t (fun u hu hut ↦ ?_) (fun ht' ↦ ?_)
    · have hju := (Finset.ne_of_mem_erase hu).symm
      apply le_antisymm _ (T.offDiagonal_nonneg j u hju)
      apply le_of_not_gt
      intro hpos
      have hn := hall u ⟨hju, hpos⟩
      rw [hsingle, Finset.mem_singleton] at hn
      exact hut hn
    · exact (ht' (Finset.mem_erase.mpr
        ⟨(T.mem_earlierNeighbors_iff.mp ht).2.1.symm, Finset.mem_univ _⟩)).elim
  rw [hsum, hA] at hrow
  exact hmin j (hgenus j hjP) (by omega)

end Langlands.AbelianScheme.NumericalType
