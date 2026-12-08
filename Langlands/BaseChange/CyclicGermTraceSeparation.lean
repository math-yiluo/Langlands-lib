import Langlands.BaseChange.HoweGermDescentComparison
import Langlands.BaseChange.HoweGermIncidenceRecurrence
import Langlands.BaseChange.HoweGermTraceTables
import Langlands.BaseChange.MinimalRepresentativeTables

/-! # Separation by the rotation trace table -/

noncomputable section

namespace Langlands.BaseChange

open Classical GeneralLinear MinimalRepresentativeTables MvPolynomial

/-- Take the parts of a partition in increasing order as consecutive block sizes. -/
def partitionBlockShape {s : ℕ} (β : s.Partition) : BlockShape s where
  length := β.parts.sort.length
  size := partitionColumnSizes β
  positive j := β.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem j.isLt))
  sum_eq := by
    calc
      ∑ i, partitionColumnSizes β i = β.parts.sort.sum := Fin.sum_univ_getElem _
      _ = s := by rw [← Multiset.sum_coe, Multiset.sort_eq, β.parts_sum]

private def tablesEquivMargins {s t : ℕ} (α : BlockShape s) (β : BlockShape t) :
    Tables α β ≃ MarginTable (fun i => 1 * α.size i) (fun j => 1 * β.size j) where
  toFun A :=
    ⟨fun i j => ⟨A.1 i j, by
      have h := Finset.single_le_sum (f := A.1 i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
      rw [A.2.1 i] at h
      simpa only [one_mul, Nat.lt_succ_iff] using h⟩,
      ⟨fun i => by simpa only [one_mul] using A.2.1 i,
        fun j => by simpa only [one_mul] using A.2.2 j⟩⟩
  invFun A := ⟨fun i j => A.1 i j,
    ⟨fun i => by simpa only [one_mul] using A.2.1 i,
      fun j => by simpa only [one_mul] using A.2.2 j⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def binaryColumnWeight {I : Type} (column : I → ℕ) : ℕ :=
  if ∀ i, column i = 0 ∨ column i = 1 then 1 else 0

private abbrev binaryMarginsFintype {I J : Type} [Fintype I] [Fintype J]
    (rows : I → ℕ) (sizes : J → ℕ) :
    Fintype (MarginTable (fun i => 1 * rows i) (fun j => 1 * sizes j)) :=
  inferInstance

private theorem sum_binaryColumnWeights {I J : Type} [Fintype I] [Fintype J]
    (rows : I → ℕ) (sizes : J → ℕ) :
    letI := binaryMarginsFintype rows sizes
    (∑ A : MarginTable (fun i => 1 * rows i) (fun j => 1 * sizes j),
      ∏ j, binaryColumnWeight (A.column j)) =
      incidenceCount sizes (Finsupp.equivFunOnFinite.symm rows) := by
  have hval (A : MarginTable (fun i => 1 * rows i) (fun j => 1 * sizes j))
      (j : J) (h : ∀ i, A.column j i = 0 ∨ A.column j i = 1) :
      binaryColumnWeight (A.column j) = 1 := ite_eq_left h
  have hzero (A : MarginTable (fun i => 1 * rows i) (fun j => 1 * sizes j))
      (j : J) (h : ¬ ∀ i, A.column j i = 0 ∨ A.column j i = 1) :
      binaryColumnWeight (A.column j) = 0 := ite_eq_right h
  have h := howeGermTraceTables I J ℕ 1 Nat.one_pos rows sizes
    (fun _ => binaryColumnWeight) (fun _ => 1) hval hzero
  simpa only [Nat.cast_id, Finset.prod_const_one, mul_one] using h

/-- The binary table count in the rotation trace is the incidence count in
the coefficient of an elementary symmetric product. -/
theorem card_binaryTables_eq_incidenceCount {s t : ℕ} (α : BlockShape s) (β : BlockShape t) :
    (Finset.univ.filter fun A : Tables α β => ∀ i j, A.1 i j ≤ 1).card =
      incidenceCount β.size (Finsupp.equivFunOnFinite.symm α.size) := by
  let marginsFintype := binaryMarginsFintype α.size β.size
  refine Eq.trans ?_ (sum_binaryColumnWeights α.size β.size)
  refine (Finset.natCast_card_filter (R := ℕ)
    (fun A : Tables α β => ∀ i j, A.1 i j ≤ 1) Finset.univ).trans ?_
  let binary (A : Tables α β) : ℕ := if ∀ i j, A.1 i j ≤ 1 then 1 else 0
  let weighted (A : MarginTable (fun i => 1 * α.size i) (fun j => 1 * β.size j)) : ℕ :=
    ∏ j, binaryColumnWeight (A.column j)
  exact Fintype.sum_equiv (tablesEquivMargins α β) binary weighted fun A => by
    have hcondition : (∀ j i, A.1 i j = 0 ∨ A.1 i j = 1) ↔ (∀ i j, A.1 i j ≤ 1) := by
      constructor
      · intro h i j
        rcases h j i with h | h <;> omega
      · intro h j i
        have := h i j
        omega
    by_cases h : ∀ i j, A.1 i j ≤ 1
    · have hcolumn (j : Fin β.length) :
          binaryColumnWeight ((tablesEquivMargins α β A).column j) = 1 :=
        ite_eq_left (hcondition.mpr h j)
      simp only [binary, weighted, ite_eq_left h, hcolumn, Finset.prod_const_one]
    · obtain ⟨j, hj⟩ := not_forall.mp (h ∘ hcondition.mp)
      have hcolumn : binaryColumnWeight ((tablesEquivMargins α β A).column j) = 0 :=
        ite_eq_right hj
      exact (ite_eq_right h).trans (Finset.prod_eq_zero (Finset.mem_univ j) hcolumn).symm

/-- The shape pairings determine the germ coefficients. -/
theorem howeGermShapePairing_injective (s : ℕ) :
    Function.Injective (howeGermShapePairing (R := ℂ) (n := s)) := by
  intro g g' h
  apply howeGermPolynomial_injective (σ := Fin s) (by simp)
  ext a
  by_cases ha : a.degree = s
  · rw [coeff_howeGermPolynomial_eq_shapePairing g a ha,
      coeff_howeGermPolynomial_eq_shapePairing g' a ha, h]
  · rw [(howeGermPolynomialPairing (Fin s) ℂ s g).1.coeff_eq_zero ha,
      (howeGermPolynomialPairing (Fin s) ℂ s g').1.coeff_eq_zero ha]

/-- A table equal to a common nonzero multiple of the signed rotation
counts separates the coefficients indexed by partitions. -/
def CyclicGermTraceSeparationStatement : Prop := open Classical in
  ∀ (s : ℕ) (c : ℂ) (T : s.Partition → BlockShape s → ℂ), c ≠ 0 →
  (∀ β α, T β α = c *
    ((Finset.univ.filter fun A : Tables α (partitionBlockShape β) =>
      ∀ i j, A.1 i j ≤ 1).card : ℂ)) →
  Function.Injective (fun germs : s.Partition → ℂ => fun α : BlockShape s =>
    ∑ β, germs β * T β α)

theorem cyclicGermTraceSeparation : CyclicGermTraceSeparationStatement := by
  intro s c T hc hT g g' h
  apply howeGermShapePairing_injective s
  funext α
  have hsum (germs : s.Partition → ℂ) :
      (∑ β, germs β * T β α) = c * howeGermShapePairing germs α := by
    rw [howeGermShapePairing, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hcard : (Finset.univ.filter fun A : Tables α (partitionBlockShape β) =>
        ∀ i j, A.1 i j ≤ 1).card =
        incidenceCount (partitionColumnSizes β) (Finsupp.equivFunOnFinite.symm α.size) :=
      card_binaryTables_eq_incidenceCount α (partitionBlockShape β)
    rw [hT, hcard]
    ring
  have ht : (∑ β, g β * T β α) = ∑ β, g' β * T β α := congrFun h α
  rw [hsum, hsum] at ht
  exact mul_left_cancel₀ hc ht

end Langlands.BaseChange
