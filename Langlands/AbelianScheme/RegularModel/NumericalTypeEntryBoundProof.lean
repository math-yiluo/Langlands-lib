import Langlands.AbelianScheme.RegularModel.NumericalTypeEntryBoundStatement
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounds for multiplicities and intersections of minimal numerical types: proof -/

open scoped BigOperators

namespace Langlands.AbelianScheme

namespace NumericalType

variable (T : NumericalType)

local notation "I" => Fin T.n
local notation "G" => intersectionGraph T.intersection T.symmetric

private def weightedMultiplicity (i : I) : ℤ :=
  T.multiplicity i * T.constantDegree i

private def edgeCoefficient (i j : I) : ℤ :=
  if i = j then 0 else T.intersection i j / T.constantDegree j

private def diagonalContribution (i : I) : ℤ :=
  -(T.multiplicity i * T.intersection i i)

private def IsMinusTwo (i : I) : Prop :=
  T.componentGenus i = 0 ∧ T.intersection i i = -2 * T.constantDegree i

local notation "b" => weightedMultiplicity T
local notation "e" => edgeCoefficient T
local notation "d" => diagonalContribution T

private theorem weightedMultiplicity_pos (i : I) : 0 < b i :=
  mul_pos (T.multiplicity_pos i) (T.constantDegree_pos i)

private theorem edgeCoefficient_mul_degree {i j : I} (h : i ≠ j) :
    e i j * T.constantDegree j = T.intersection i j := by
  rw [edgeCoefficient, ite_eq_right h]
  exact Int.ediv_mul_cancel ((T.symmetric.apply i j) ▸ T.constantDegree_dvd j i)

private theorem edgeCoefficient_nonneg (i j : I) : 0 ≤ e i j := by
  by_cases h : i = j
  · simp [edgeCoefficient, h]
  · simpa only [edgeCoefficient, ite_eq_right h] using
      Int.ediv_nonneg (T.offDiagonal_nonneg i j h) (T.constantDegree_pos j).le

private theorem edgeCoefficient_pos {i j : I} (h : (G).Adj i j) : 0 < e i j := by
  have hp := h.2
  rw [← edgeCoefficient_mul_degree T h.1] at hp
  by_contra! hle
  exact (not_le_of_gt hp) (mul_nonpos_of_nonpos_of_nonneg hle (T.constantDegree_pos j).le)

private theorem edgeCoefficient_eq_zero {i j : I} (h : ¬(G).Adj i j) : e i j = 0 := by
  by_cases hij : i = j
  · simp [edgeCoefficient, hij]
  · have hzero : T.intersection i j = 0 :=
      le_antisymm (le_of_not_gt fun hp ↦ h ⟨hij, hp⟩) (T.offDiagonal_nonneg i j hij)
    simp [edgeCoefficient, hij, hzero]

private theorem edgeContribution_eq {i j : I} (h : i ≠ j) :
    e i j * b j = T.multiplicity j * T.intersection i j := by
  calc
    e i j * b j = T.multiplicity j * (e i j * T.constantDegree j) := by
      unfold weightedMultiplicity
      ring
    _ = _ := by rw [edgeCoefficient_mul_degree T h]

private theorem diagonalContribution_eq_sum (i : I) : d i = ∑ j, e i j * b j := by
  classical
  have hrow : (∑ j, T.intersection i j * T.multiplicity j) = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun T.mulVec_multiplicity i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow ⊢
  have hsum : ∑ j ∈ Finset.univ.erase i, e i j * b j =
      ∑ j ∈ Finset.univ.erase i, T.intersection i j * T.multiplicity j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [edgeContribution_eq T (Finset.ne_of_mem_erase hj).symm, mul_comm]
  rw [hsum]
  have hdiag : e i i = 0 := by simp [edgeCoefficient]
  simp only [hdiag, zero_mul, zero_add]
  unfold diagonalContribution
  rw [mul_comm]
  omega

private theorem sum_edge_le (i : I) (s : Finset I) : ∑ j ∈ s, e i j * b j ≤ d i := by
  rw [diagonalContribution_eq_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
  exact fun j _ _ ↦ mul_nonneg (edgeCoefficient_nonneg T i j) (weightedMultiplicity_pos T j).le

private theorem diagonal_eq_sum_of_neighbors (i : I) (s : Finset I)
    (hs : ∀ j, (G).Adj i j → j ∈ s) : d i = ∑ j ∈ s, e i j * b j := by
  rw [diagonalContribution_eq_sum]
  symm
  apply Finset.sum_subset (Finset.subset_univ s)
  intro j _ hj
  rw [edgeCoefficient_eq_zero T (fun ha ↦ hj (hs j ha)), zero_mul]

private theorem weightedMultiplicity_le_edge {i j : I} (h : (G).Adj i j) :
    b j ≤ e i j * b j := by
  calc
    b j = 1 * b j := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by have := edgeCoefficient_pos T h; omega)
      (weightedMultiplicity_pos T j).le

private theorem edge_le_diagonal (i j : I) : e i j * b j ≤ d i := by
  simpa using sum_edge_le T i {j}

private theorem diagonalContribution_pos [Nontrivial I] (i : I) : 0 < d i := by
  obtain ⟨j, hj⟩ := T.connected.preconnected.exists_adj_of_nontrivial i
  exact (weightedMultiplicity_pos T j).trans_le
    ((weightedMultiplicity_le_edge T hj).trans (edge_le_diagonal T i j))

private theorem diagonalContribution_of_minusTwo {i : I} (h : IsMinusTwo T i) :
    d i = 2 * b i := by
  rw [diagonalContribution, h.2, weightedMultiplicity]
  ring

private theorem weightedMultiplicity_le_twice {i j : I} (hi : IsMinusTwo T i) (h : (G).Adj i j) :
    b j ≤ 2 * b i := by
  rw [← diagonalContribution_of_minusTwo T hi]
  exact (weightedMultiplicity_le_edge T h).trans (edge_le_diagonal T i j)

private theorem two_edge_le {i j k : I} (hjk : j ≠ k) :
    e i j * b j + e i k * b k ≤ d i := by
  classical
  simpa [Finset.sum_insert, hjk] using sum_edge_le T i {j, k}

private theorem three_edge_le {i j k l : I} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    e i j * b j + e i k * b k + e i l * b l ≤ d i := by
  classical
  simpa [Finset.sum_insert, hjk, hjl, hkl, add_assoc] using sum_edge_le T i {j, k, l}

private theorem concavity {i j k : I} (hi : IsMinusTwo T i) (hj : (G).Adj i j) (hk : (G).Adj i k)
    (hne : j ≠ k) : b j + b k ≤ 2 * b i := by
  rw [← diagonalContribution_of_minusTwo T hi]
  exact (add_le_add (weightedMultiplicity_le_edge T hj) (weightedMultiplicity_le_edge T hk)).trans
    (two_edge_le T hne)

private theorem no_neighbor_just_below_maximum {v u : I}
    (hv : IsMinusTwo T v) (hu : (G).Adj v u)
    (hnear : 5 * b v < 6 * b u) (hlt : b u < b v)
    (hmax : ∀ z, IsMinusTwo T z → b z ≤ b v)
    (hnbr : ∀ z, (G).Adj v z → IsMinusTwo T z)
    (hnbr₂ : ∀ z t, (G).Adj v z → (G).Adj z t → IsMinusTwo T t) :
    False := by
  classical
  have hm := weightedMultiplicity_pos T v
  have hbu := weightedMultiplicity_pos T u
  have hd := diagonalContribution_of_minusTwo T hv
  have hhalf (z : I) (hz : (G).Adj v z) : b v ≤ 2 * b z :=
    weightedMultiplicity_le_twice T (hnbr z hz) hz.symm
  have hback : e v u = 1 := by
    have hc := edgeCoefficient_pos T hu
    by_contra hne
    have htwo : 2 ≤ e v u := by omega
    have hp := mul_le_mul_of_nonneg_right htwo hbu.le
    have honly (z : I) (hz : (G).Adj v z) : z ∈ ({u} : Finset I) := by
      by_contra hzu
      have huz : u ≠ z := fun h ↦ hzu (by simp [h])
      have hsum := two_edge_le T (i := v) huz
      have hcz := weightedMultiplicity_le_edge T hz
      have hzhalf := hhalf z hz
      omega
    have hsum : d v = e v u * b u := by
      simpa using diagonal_eq_sum_of_neighbors T v {u} honly
    by_cases hsmall : e v u ≤ 2
    · have hle := mul_le_mul_of_nonneg_right hsmall hbu.le
      omega
    · have hthree : 3 ≤ e v u := by omega
      have hle := mul_le_mul_of_nonneg_right hthree hbu.le
      omega
  by_cases hbranch : ∃ z t, z ≠ u ∧ (G).Adj v z ∧ t ≠ v ∧ (G).Adj z t
  · obtain ⟨z, t, hzu, hvz, htv, hzt⟩ := hbranch
    have hzlarge : 2 * b v ≤ 3 * b z := by
      have hzsum := concavity T (hnbr z hvz) hvz.symm hzt htv.symm
      have hthalf := weightedMultiplicity_le_twice T (hnbr₂ z t hvz hzt) hzt.symm
      omega
    have honly (w : I) (hw : (G).Adj v w) : w ∈ ({u, z} : Finset I) := by
      by_contra hno
      have hwu : w ≠ u := fun h ↦ hno (by simp [h])
      have hwz : w ≠ z := fun h ↦ hno (by simp [h])
      have hsum := three_edge_le T (i := v) hzu.symm hwu.symm hwz.symm
      rw [hback, one_mul] at hsum
      have hzw := weightedMultiplicity_le_edge T hvz
      have hww := weightedMultiplicity_le_edge T hw
      have hwhalf := hhalf w hw
      omega
    have hsum : d v = b u + e v z * b z := by
      simpa [Finset.sum_insert, hzu.symm, hback] using diagonal_eq_sum_of_neighbors T v {u, z} honly
    have hzpos := edgeCoefficient_pos T hvz
    have hzmax := hmax z (hnbr z hvz)
    have htwo : 2 ≤ e v z := by
      by_contra! hlt₂
      have heq : e v z = 1 := by omega
      rw [heq, one_mul] at hsum
      omega
    have hz := mul_le_mul_of_nonneg_right htwo (weightedMultiplicity_pos T z).le
    omega
  · have hzleaf (z : I) (hzu : z ≠ u) :
        2 * (e v z * b z) = (e v z * e z v) * b v := by
      by_cases hvz : (G).Adj v z
      · have honly (t : I) (hzt : (G).Adj z t) : t ∈ ({v} : Finset I) := by
          by_contra ht
          exact hbranch ⟨z, t, hzu, hvz, by simpa using ht, hzt⟩
        have heq : 2 * b z = e z v * b v := by
          simpa [diagonalContribution_of_minusTwo T (hnbr z hvz)] using
            diagonal_eq_sum_of_neighbors T z {v} honly
        calc
          2 * (e v z * b z) = e v z * (2 * b z) := by ring
          _ = _ := by rw [heq, mul_assoc]
      · simp [edgeCoefficient_eq_zero T hvz]
    let s := Finset.univ.erase u
    let k := ∑ z ∈ s, e v z * e z v
    have hsum : d v = b u + ∑ z ∈ s, e v z * b z := by
      rw [diagonalContribution_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), hback, one_mul]
    have hmul : 2 * (∑ z ∈ s, e v z * b z) = k * b v := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun z hz ↦ hzleaf z (Finset.ne_of_mem_erase hz)
    by_cases hk : k ≤ 2
    · have hle := mul_le_mul_of_nonneg_right hk hm.le
      omega
    · have hk' : 3 ≤ k := by omega
      have hle := mul_le_mul_of_nonneg_right hk' hm.le
      omega

private def HasMaximumWeight (v : I) : Prop :=
  IsMinusTwo T v ∧ ∀ j, IsMinusTwo T j → b j ≤ b v

private theorem exists_shortest_walk (S U : Set I) (hS : S.Nonempty) (hU : U.Nonempty) :
    ∃ a ∈ S, ∃ v ∈ U, ∃ p : (G).Walk a v,
      ∀ {a' v'}, a' ∈ S → v' ∈ U → ∀ w : (G).Walk a' v', p.length ≤ w.length := by
  classical
  let P (k : ℕ) : Prop := ∃ a ∈ S, ∃ v ∈ U, ∃ w : (G).Walk a v, w.length = k
  have hP : ∃ k, P k := by
    obtain ⟨a, ha⟩ := hS
    obtain ⟨v, hv⟩ := hU
    obtain ⟨w, _⟩ := T.connected.exists_isPath a v
    exact ⟨w.length, a, ha, v, hv, w, rfl⟩
  obtain ⟨a, ha, v, hv, p, hp⟩ := Nat.find_spec hP
  refine ⟨a, ha, v, hv, p, ?_⟩
  intro a' v' ha' hv' w
  rw [hp]
  exact Nat.find_min' hP ⟨a', ha', v', hv', w, rfl⟩

private theorem exists_short_walk_to_maximum (S : Set I) (hS : S.Nonempty)
    (hS' : ∀ j ∉ S, IsMinusTwo T j) (hminus : ∃ j, IsMinusTwo T j) :
    ∃ a ∈ S, ∃ v, HasMaximumWeight T v ∧
      ∃ p : (G).Walk a v, p.length ≤ 6 ∧
        ∀ k, 0 < k → k ≤ p.length → IsMinusTwo T (p.getVert k) := by
  classical
  let U : Set I := {v | HasMaximumWeight T v}
  have hU : U.Nonempty := by
    let s := Finset.univ.filter (IsMinusTwo T)
    have hs : s.Nonempty := by
      obtain ⟨j, hj⟩ := hminus
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image s b hs
    exact ⟨v, (Finset.mem_filter.mp hv).2, fun j hj ↦ hmax j (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hj⟩)⟩
  obtain ⟨a, ha, v, hv, p, hp⟩ := exists_shortest_walk T S U hS hU
  have hinside (k : ℕ) (hk₀ : 0 < k) (hk : k ≤ p.length) :
      IsMinusTwo T (p.getVert k) := by
    apply hS'
    intro hs
    have hshort := hp hs hv (p.drop k)
    rw [SimpleGraph.Walk.drop_length] at hshort
    omega
  refine ⟨a, ha, v, hv, p, ?_, hinside⟩
  by_contra! hlong
  have hpath : p.IsPath := by
    have hp' : p.bypass = p := (SimpleGraph.Walk.length_le_bypass_length_iff p).mp
      (hp ha hv p.bypass)
    rw [← hp']
    exact SimpleGraph.Walk.bypass_isPath _
  let u := p.getVert (p.length - 1)
  have huv : (G).Adj u v := by
    have h := p.adj_getVert_succ (i := p.length - 1) (by omega)
    rwa [show p.length - 1 + 1 = p.length by omega, SimpleGraph.Walk.getVert_length] at h
  have hu_not : u ∉ U := by
    intro hu
    have h := hp ha hu (p.take (p.length - 1))
    rw [SimpleGraph.Walk.take_length, min_eq_left (Nat.sub_le _ _)] at h
    omega
  have hvmax : HasMaximumWeight T v := hv
  have hu_lt : b u < b v := by
    have hu : IsMinusTwo T u := hinside (p.length - 1) (by omega) (Nat.sub_le _ _)
    refine lt_of_le_of_ne (hvmax.2 u hu) fun heq ↦ hu_not ⟨hu, ?_⟩
    intro i hi
    exact (hvmax.2 i hi).trans_eq heq.symm
  have hnbr (z : I) (hz : (G).Adj v z) : IsMinusTwo T z := by
    apply hS'
    intro hzs
    have h := hp hzs hv hz.symm.toWalk
    simp at h
    omega
  have hnbr₂ (z t : I) (hz : (G).Adj v z) (ht : (G).Adj z t) : IsMinusTwo T t := by
    apply hS'
    intro hts
    have h := hp hts hv (SimpleGraph.Walk.cons ht.symm hz.symm.toWalk)
    simp at h
    omega
  let w (k : ℕ) := b (p.getVert (p.length - k))
  have hconcave (k : ℕ) (hk : k + 2 < p.length) :
      w (k + 2) + w k ≤ 2 * w (k + 1) := by
    let t := p.length - (k + 2)
    have ht : t + 2 ≤ p.length := by dsimp [t]; omega
    have hne : p.getVert t ≠ p.getVert (t + 2) := by
      intro heq
      have he := hpath.getVert_injOn (show t ≤ p.length by omega) ht heq
      omega
    have h := concavity T (hinside (t + 1) (by omega) (by omega))
      (p.adj_getVert_succ (i := t) (by omega)).symm
      (p.adj_getVert_succ (i := t + 1) (by omega)) hne
    dsimp [w]
    rwa [show t + 2 = p.length - k by dsimp [t]; omega,
      show t + 1 = p.length - (k + 1) by dsimp [t]; omega] at h
  have h0 : w 2 + w 0 ≤ 2 * w 1 := hconcave 0 (by omega)
  have h1 : w 3 + w 1 ≤ 2 * w 2 := hconcave 1 (by omega)
  have h2 : w 4 + w 2 ≤ 2 * w 3 := hconcave 2 (by omega)
  have h3 : w 5 + w 3 ≤ 2 * w 4 := hconcave 3 (by omega)
  have h4 : w 6 + w 4 ≤ 2 * w 5 := hconcave 4 (by omega)
  have hpos : 0 < w 6 := weightedMultiplicity_pos T _
  have hnear : 5 * w 0 < 6 * w 1 := by omega
  exact no_neighbor_just_below_maximum T hvmax.1 huv.symm
    (by simpa [w, u, SimpleGraph.Walk.getVert_length] using hnear)
    hu_lt hvmax.2 hnbr hnbr₂

private theorem weightedMultiplicity_le_on_walk {a v : I} (p : (G).Walk a v)
    {k t : ℕ} (ht : k + t ≤ p.length)
    (hp : ∀ j, k ≤ j → j < p.length → IsMinusTwo T (p.getVert j)) :
    b (p.getVert (k + t)) ≤ (2 : ℤ) ^ t * b (p.getVert k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := weightedMultiplicity_le_twice T (hp (k + t) (by omega) (by omega))
      (p.adj_getVert_succ (i := k + t) (by omega))
    calc
      _ ≤ 2 * b (p.getVert (k + t)) := hstep
      _ ≤ 2 * ((2 : ℤ) ^ t * b (p.getVert k)) := mul_le_mul_of_nonneg_left (ih (by omega)) (by decide)
      _ = _ := by rw [pow_succ]; ring

private def genusContribution (i : I) : ℤ :=
  2 * b i * ((T.componentGenus i : ℤ) - 1) + d i

local notation "c" => genusContribution T

private theorem genusContribution_of_minusTwo {i : I} (hi : IsMinusTwo T i) : c i = 0 := by
  rw [genusContribution, hi.1, diagonalContribution_of_minusTwo T hi]
  push_cast
  ring

private theorem genusContribution_of_not_minusTwo [Nontrivial I]
    (hmin : T.IsMinimal) {i : I} (hi : ¬IsMinusTwo T i) :
    0 < c i ∧ d i ≤ 3 * c i := by
  have hdpos := diagonalContribution_pos T i
  have hbpos := weightedMultiplicity_pos T i
  by_cases hg : T.componentGenus i = 0
  · obtain ⟨q, hq⟩ := T.constantDegree_dvd i i
    have hdq : d i = -q * b i := by
      unfold diagonalContribution weightedMultiplicity
      rw [hq]
      ring
    have hqneg : q < 0 := by
      by_contra! hqnonneg
      have h := mul_nonpos_of_nonpos_of_nonneg (show -q ≤ 0 by omega) hbpos.le
      omega
    have hq₁ : q ≠ -1 := by
      intro h
      exact hmin i hg (by rw [hq, h]; ring)
    have hq₂ : q ≠ -2 := by
      intro h
      exact hi ⟨hg, by rw [hq, h]; ring⟩
    have hq₃ : 3 ≤ -q := by omega
    have hle := mul_le_mul_of_nonneg_right hq₃ hbpos.le
    have hc : c i = d i - 2 * b i := by
      rw [genusContribution, hg]
      push_cast
      ring
    omega
  · have hg' : 0 ≤ (T.componentGenus i : ℤ) - 1 := by omega
    have hnonneg : 0 ≤ 2 * b i * ((T.componentGenus i : ℤ) - 1) :=
      mul_nonneg (by omega) hg'
    unfold genusContribution
    omega

private theorem sum_genusContribution {g : ℤ} (hg : T.HasGenus g) :
    ∑ i, c i = 2 * (g - 1) := by
  rw [NumericalType.HasGenus] at hg
  rw [hg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold genusContribution weightedMultiplicity diagonalContribution
  ring

private theorem diagonal_bound [Nontrivial I] (g : ℕ) (hg : 0 < g) (hmin : T.IsMinimal)
    (hgen : T.HasGenus (g : ℤ))
    (hpoint : g = 1 → ∃ j, T.multiplicity j = 1 ∧ T.constantDegree j = 1) (i : I) :
    d i ≤ 768 * (g : ℤ) := by
  classical
  have hsum := sum_genusContribution T hgen
  have hnonneg (j : I) : 0 ≤ c j := by
    by_cases hj : IsMinusTwo T j
    · rw [genusContribution_of_minusTwo T hj]
    · exact (genusContribution_of_not_minusTwo T hmin hj).1.le
  have hsmall (j : I) (hj : ¬IsMinusTwo T j) : d j ≤ 6 * ((g : ℤ) - 1) := by
    have hc : c j ≤ ∑ j', c j' :=
      Finset.single_le_sum (fun j' _ ↦ hnonneg j') (Finset.mem_univ j)
    have hd := (genusContribution_of_not_minusTwo T hmin hj).2
    omega
  by_cases hg₁ : g = 1
  · have hall (j : I) : IsMinusTwo T j := by
      by_contra hj
      have h := (genusContribution_of_not_minusTwo T hmin hj).1
      have hl := Finset.single_le_sum (f := c) (fun j' _ ↦ hnonneg j') (Finset.mem_univ j)
      omega
    obtain ⟨j, hjm, hjw⟩ := hpoint hg₁
    obtain ⟨a, ha, v, hv, p, hshort, _⟩ :=
      exists_short_walk_to_maximum T {j} ⟨j, by simp⟩ (fun w _ ↦ hall w) ⟨j, hall j⟩
    have hb : b a = 1 := by
      have ha' : a = j := by simpa using ha
      simp [weightedMultiplicity, ha', hjm, hjw]
    have hpow : (2 : ℤ) ^ p.length ≤ 64 :=
      pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hshort
    have hle := weightedMultiplicity_le_on_walk T p (k := 0) (t := p.length) (by simp)
      (fun w _ _ ↦ hall (p.getVert w))
    simp only [zero_add, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero,
      hb, mul_one] at hle
    have hi := hv.2 i (hall i)
    rw [diagonalContribution_of_minusTwo T (hall i)]
    omega
  · by_cases hi : IsMinusTwo T i
    · let S : Set I := {j | ¬IsMinusTwo T j}
      have hS : S.Nonempty := by
        by_contra h
        have hzero (j : I) : c j = 0 :=
          genusContribution_of_minusTwo T (by
            by_contra hj
            exact h ⟨j, hj⟩)
        rw [show (∑ j, c j) = 0 by simp [hzero]] at hsum
        omega
      obtain ⟨a, ha, v, hv, p, hshort, hinside⟩ :=
        exists_short_walk_to_maximum T S hS (fun _ h ↦ not_not.mp h) ⟨i, hi⟩
      have hne : a ≠ v := fun h ↦ ha (h.symm ▸ hv.1)
      have hd₀ : 0 < p.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp (p.not_nil_of_ne hne)
      have hadj : (G).Adj a (p.getVert 1) := by
        simpa using p.adj_getVert_succ (i := 0) hd₀
      have hb₁ : b (p.getVert 1) ≤ 6 * ((g : ℤ) - 1) :=
        (weightedMultiplicity_le_edge T hadj).trans
          ((edge_le_diagonal T _ _).trans (hsmall a ha))
      have hle := weightedMultiplicity_le_on_walk T p (k := 1) (t := p.length - 1)
        (by omega) (fun w hw hw' ↦ hinside w (by omega) hw'.le)
      rw [show 1 + (p.length - 1) = p.length by omega, SimpleGraph.Walk.getVert_length] at hle
      have hpow : (2 : ℤ) ^ (p.length - 1) ≤ 64 :=
        pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by omega : p.length - 1 ≤ 6)
      have hprod :=
        (mul_le_mul_of_nonneg_right hpow (weightedMultiplicity_pos T (p.getVert 1)).le).trans
          (mul_le_mul_of_nonneg_left hb₁ (by decide : (0 : ℤ) ≤ 64))
      have hmax := hv.2 i hi
      rw [diagonalContribution_of_minusTwo T hi]
      omega
    · have h := hsmall i hi
      omega

private theorem bounds_from_diagonal [Nontrivial I] (B : ℤ) (hB : ∀ i, d i ≤ B) :
    (∀ i, T.multiplicity i ≤ B) ∧ (∀ i j, |T.intersection i j| ≤ B) := by
  have hneg (i : I) : T.intersection i i < 0 := by
    by_contra! h
    have hp := mul_nonneg (T.multiplicity_pos i).le h
    have hd := diagonalContribution_pos T i
    unfold diagonalContribution at hd
    omega
  have hone (i : I) : 1 ≤ T.multiplicity i := by
    have hm := T.multiplicity_pos i
    omega
  constructor
  · intro i
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ -T.intersection i i by have := hneg i; omega)
      (T.multiplicity_pos i).le
    have hd := hB i
    unfold diagonalContribution at hd
    rw [mul_one, mul_neg] at h
    omega
  · intro i j
    by_cases hij : i = j
    · subst j
      rw [abs_of_neg (hneg i)]
      have h := mul_le_mul_of_nonneg_right (hone i) (neg_nonneg.mpr (hneg i).le)
      have hd := hB i
      unfold diagonalContribution at hd
      rw [one_mul, mul_neg] at h
      omega
    · rw [abs_of_nonneg (T.offDiagonal_nonneg i j hij)]
      have h := mul_le_mul_of_nonneg_right (hone j) (T.offDiagonal_nonneg i j hij)
      rw [one_mul, ← edgeContribution_eq T hij] at h
      exact h.trans ((edge_le_diagonal T i j).trans (hB i))

private theorem sub_singleton_bound [Subsingleton I] (g : ℕ) (hg : 0 < g)
    (hgen : T.HasGenus (g : ℤ))
    (hpoint : g = 1 → ∃ j, T.multiplicity j = 1 ∧ T.constantDegree j = 1) :
    (∀ i, T.multiplicity i ≤ 768 * (g : ℤ)) ∧ (∀ i j, |T.intersection i j| ≤ 768 * (g : ℤ)) := by
  classical
  have hsingle (i : I) (f : I → ℤ) : ∑ j, f j = f i :=
    Finset.sum_eq_single i (fun j _ hji ↦ (hji (Subsingleton.elim _ _)).elim) (by simp)
  have hzero (i j : I) : T.intersection i j = 0 := by
    have h := congrFun T.mulVec_multiplicity i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, hsingle i] at h
    rw [Subsingleton.elim j i]
    exact (mul_eq_zero.mp h).resolve_right (T.multiplicity_pos i).ne'
  constructor
  · intro i
    by_cases hg₁ : g = 1
    · obtain ⟨j, hj, _⟩ := hpoint hg₁
      have hi : T.multiplicity i = 1 := Subsingleton.elim j i ▸ hj
      omega
    · rw [NumericalType.HasGenus, hsingle i, hzero i i, sub_zero] at hgen
      have hm := T.multiplicity_pos i
      have hw := T.constantDegree_pos i
      have hpos : 0 < 2 * ((g : ℤ) - 1) := by omega
      rw [hgen] at hpos
      have hterm : 0 < 2 * T.constantDegree i * ((T.componentGenus i : ℤ) - 1) := by
        by_contra! hn
        exact (not_le_of_gt hpos) (mul_nonpos_of_nonneg_of_nonpos hm.le hn)
      have hle := mul_le_mul_of_nonneg_left (show
        1 ≤ 2 * T.constantDegree i * ((T.componentGenus i : ℤ) - 1) by omega) hm.le
      rw [mul_one, ← hgen] at hle
      omega
  · intro i j
    rw [hzero i j, abs_zero]
    omega

private theorem sum_intersection_nonpos (j₀ : I) (hj₀ : T.multiplicity j₀ = 1) :
    (∑ i, ∑ j, T.intersection i j) ≤ 0 ∧
      ((∑ i, ∑ j, T.intersection i j) = 0 → ∀ i, T.multiplicity i = 1) := by
  let a (i j : I) : ℚ := T.intersection i j
  let m (i : I) : ℚ := T.multiplicity i
  let E (i j : I) : ℚ := a i j * ((m i - m j) ^ 2 / (m i * m j))
  have hm (i : I) : 0 < m i := by
    change 0 < (T.multiplicity i : ℚ)
    exact_mod_cast T.multiplicity_pos i
  have hneg (i j : I) (h : i ≠ j) : 0 ≤ a i j := by
    change 0 ≤ (T.intersection i j : ℚ)
    exact_mod_cast T.offDiagonal_nonneg i j h
  have hE (i j : I) : 0 ≤ E i j := by
    by_cases h : i = j
    · subst j
      simp [E]
    · exact mul_nonneg (hneg i j h)
        (div_nonneg (sq_nonneg _) (mul_pos (hm i) (hm j)).le)
  have hrow (i : I) : (∑ j, a i j * m j) = 0 := by
    have h : (∑ j, T.intersection i j * T.multiplicity j) = 0 := congrFun T.mulVec_multiplicity i
    change (∑ j, (T.intersection i j : ℚ) * (T.multiplicity j : ℚ)) = 0
    exact_mod_cast h
  have hs : (∑ i, ∑ j, a i j * (m j / m i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp_rw [← mul_div_assoc, ← Finset.sum_div, hrow i, zero_div]
  have hsymm : (∑ i, ∑ j, a i j * (m i / m j)) = 0 := by
    rw [Finset.sum_comm]
    calc
      ∑ i, ∑ j, a j i * (m j / m i) = ∑ i, ∑ j, a i j * (m j / m i) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        exact congrArg (fun u : ℤ ↦ (u : ℚ) * (m j / m i)) (T.symmetric.apply i j)
      _ = 0 := hs
  have hsum : (∑ i, ∑ j, E i j) = -2 * ∑ i, ∑ j, a i j := by
    calc
      ∑ i, ∑ j, E i j =
          ∑ i, ∑ j, (a i j * (m i / m j) + a i j * (m j / m i) - 2 * a i j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [E]
        field_simp [(hm i).ne', (hm j).ne']
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          hs, hsymm, zero_add, zero_sub, neg_mul]
  have hsumNonneg : 0 ≤ ∑ i, ∑ j, E i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hE i j
  constructor
  · have hI : (∑ i, ∑ j, a i j) ≤ 0 := by linarith
    change (∑ i, ∑ j, (T.intersection i j : ℚ)) ≤ 0 at hI
    exact_mod_cast hI
  · intro hI
    have hz : (∑ i, ∑ j, a i j) = 0 := by
      change (∑ i, ∑ j, (T.intersection i j : ℚ)) = 0
      exact_mod_cast hI
    rw [hz, mul_zero] at hsum
    have heq {i j : I} (hij : (G).Adj i j) : m i = m j := by
      have hEi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hE i j)).mp hsum i (Finset.mem_univ _)
      have hEij := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ hE i j)).mp hEi j (Finset.mem_univ _)
      have hpos : 0 < a i j := by
        change 0 < (T.intersection i j : ℚ)
        exact_mod_cast hij.2
      have hpow : (m i - m j) ^ 2 = 0 := by
        have hh := (mul_eq_zero.mp hEij).resolve_left hpos.ne'
        exact (div_eq_zero_iff.mp hh).resolve_right (mul_pos (hm i) (hm j)).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hpow)
    have hwalk {i j : I} (p : (G).Walk i j) : m i = m j := by
      induction p with
      | nil => rfl
      | cons h _ ih => exact (heq h).trans ih
    intro i
    obtain ⟨w⟩ := T.connected i j₀
    have hq : m i = 1 := (hwalk w).trans (by simp [m, hj₀])
    change (T.multiplicity i : ℚ) = 1 at hq
    exact_mod_cast hq

/-- The reduced genus calculated by the component Euler characteristics and pairwise
intersections is at most the numerical genus. Equality in a minimal numerical type
with a multiplicity-one component forces all multiplicities to be one. -/
theorem reducedGenus_le_of_hasGenus (g h : ℤ) (hmin : T.IsMinimal) (hgen : T.HasGenus g)
    (j₀ : I) (hj₀ : T.multiplicity j₀ = 1)
    (hred : 2 * (h - 1) =
      (∑ i, (2 * T.constantDegree i * ((T.componentGenus i : ℤ) - 1) - T.intersection i i)) +
        ∑ i, ∑ j, T.intersection i j) :
    h ≤ g ∧ (h = g → ∀ i, T.multiplicity i = 1) := by
  let q (i : I) := 2 * T.constantDegree i * ((T.componentGenus i : ℤ) - 1) - T.intersection i i
  have hc (i : I) : T.multiplicity i * q i = c i := by
    unfold q genusContribution weightedMultiplicity diagonalContribution
    ring
  have hsum : 0 ≤ ∑ i, (T.multiplicity i - 1) * q i := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    by_cases hn : Nontrivial I
    · let : Nontrivial I := hn
      have hci : 0 ≤ c i := by
        by_cases hi : IsMinusTwo T i
        · rw [genusContribution_of_minusTwo T hi]
        · exact (genusContribution_of_not_minusTwo T hmin hi).1.le
      have hq : 0 ≤ q i := by
        by_contra! h
        exact (not_lt_of_ge hci) (hc i ▸ mul_neg_of_pos_of_neg (T.multiplicity_pos i) h)
      exact mul_nonneg (by have := T.multiplicity_pos i; omega) hq
    · let : Subsingleton I := not_nontrivial_iff_subsingleton.mp hn
      have hi : T.multiplicity i = 1 := Subsingleton.elim j₀ i ▸ hj₀
      simp [hi]
  have hdiff : (∑ i, (T.multiplicity i - 1) * q i) =
      (∑ i, T.multiplicity i * q i) - ∑ i, q i := by
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  obtain ⟨ha, haeq⟩ := sum_intersection_nonpos T j₀ hj₀
  change 2 * (g - 1) = ∑ i, T.multiplicity i * q i at hgen
  change 2 * (h - 1) = (∑ i, q i) + ∑ i, ∑ j, T.intersection i j at hred
  exact ⟨by omega, fun he ↦ haeq (by omega)⟩

end NumericalType

/-- The entry bound follows from the numerical genus formula and the concavity
of weighted multiplicities along chains of `(-2)`-indices. -/
theorem numericalTypeEntryBound : NumericalTypeEntryBoundStatement := by
  intro T g hg hmin hgen hpoint
  by_cases h : Nontrivial (Fin T.n)
  · let : Nontrivial (Fin T.n) := h
    exact T.bounds_from_diagonal _ (T.diagonal_bound g hg hmin hgen hpoint)
  · let : Subsingleton (Fin T.n) := not_nontrivial_iff_subsingleton.mp h
    exact T.sub_singleton_bound g hg hgen hpoint

end Langlands.AbelianScheme
