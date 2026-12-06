import Langlands.BaseChange.HoweGermPolynomialPairing

/-! # The matrix sum for the rotation-test trace -/

noncomputable section

namespace Langlands.BaseChange

open Classical

universe u v w

variable {σ : Type u} {ι : Type v} [Fintype σ] [Fintype ι]

/-- Nonnegative integer tables with prescribed row and column sums. The
row sum bounds every entry in the row. -/
abbrev MarginTable (rows : σ → ℕ) (sizes : ι → ℕ) :=
  {A : (i : σ) → ι → Fin (rows i + 1) //
    (∀ i, ∑ j, (A i j : ℕ) = rows i) ∧ (∀ j, ∑ i, (A i j : ℕ) = sizes j)}

/-- The column of a table, viewed as a function of its row index. -/
def MarginTable.column {rows : σ → ℕ} {sizes : ι → ℕ}
    (A : MarginTable rows sizes) (j : ι) (i : σ) : ℕ :=
  A.val i j

private abbrev IncidenceTable (rows : σ → ℕ) (sizes : ι → ℕ) :=
  {t : IncidenceColumns σ sizes // incidenceExponents t = Finsupp.equivFunOnFinite.symm rows}

private abbrev ScaledIncidenceTable (r : ℕ) (rows : σ → ℕ) (sizes : ι → ℕ) :=
  {A : MarginTable (fun i => r * rows i) (fun j => r * sizes j) //
    ∀ j i, A.column j i = 0 ∨ A.column j i = r}

omit [Fintype σ] in
private theorem incidenceExponents_apply {sizes : ι → ℕ}
    (t : IncidenceColumns σ sizes) (i : σ) :
    incidenceExponents t i = ∑ j, if i ∈ (t j).val then 1 else 0 := by
  simp only [incidenceExponents, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq']

private theorem sum_incidenceColumn (s : Finset σ) :
    (∑ i, if i ∈ s then 1 else 0) = s.card := by
  rw [← Finset.sum_filter]
  simp

private theorem incidenceTable_row_sum {rows : σ → ℕ} {sizes : ι → ℕ}
    (t : IncidenceTable rows sizes) (i : σ) :
    (∑ j, if i ∈ (t.val j).val then 1 else 0) = rows i := by
  rw [← incidenceExponents_apply, t.property]
  rfl

private theorem incidenceCount_eq_card (rows : σ → ℕ) (sizes : ι → ℕ) :
    incidenceCount sizes (Finsupp.equivFunOnFinite.symm rows) =
      Fintype.card (IncidenceTable rows sizes) :=
  (Fintype.card_subtype _).symm

/-- In the single Steinberg factor calculation, the `r` columns each have
size equal to the sum of the unscaled rows. A surviving table has every
positive row filled with ones. -/
theorem incidenceCount_repeated_columns [Nonempty ι] (rows : σ → ℕ) :
    incidenceCount (fun _ : ι => ∑ i, rows i)
        (Finsupp.equivFunOnFinite.symm (fun i => Fintype.card ι * rows i)) =
      if ∀ i, rows i ≤ 1 then 1 else 0 := by
  let r := Fintype.card ι
  let sizes : ι → ℕ := fun _ => ∑ i, rows i
  let scaledRows : σ → ℕ := fun i => r * rows i
  change incidenceCount sizes (Finsupp.equivFunOnFinite.symm scaledRows) = _
  rw [incidenceCount_eq_card]
  have hr : 0 < r := Fintype.card_pos
  have hbound (t : IncidenceTable scaledRows sizes) (i : σ) : rows i ≤ 1 := by
    apply Nat.le_of_mul_le_mul_left _ hr
    calc
      r * rows i = ∑ j, if i ∈ (t.val j).val then 1 else 0 := (incidenceTable_row_sum t i).symm
      _ ≤ ∑ _j : ι, (1 : ℕ) := Finset.sum_le_sum fun j _ => by split <;> decide
      _ = r * 1 := by simp [r]
  by_cases h : ∀ i, rows i ≤ 1
  · rw [ite_eq_left h]
    let s : Finset σ := Finset.univ.filter fun i => rows i = 1
    have hs (i : σ) : (if i ∈ s then 1 else 0) = rows i := by
      obtain hi := h i
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      split <;> omega
    have hcard : s.card = ∑ i, rows i :=
      (sum_incidenceColumn s).symm.trans (Finset.sum_congr rfl fun i _ => hs i)
    let t : IncidenceTable scaledRows sizes := ⟨fun _ => ⟨s, hcard⟩, by
      ext i
      change incidenceExponents (fun _ : ι => ⟨s, hcard⟩) i = r * rows i
      rw [incidenceExponents_apply]
      simp [hs i, r]⟩
    let : Unique (IncidenceTable scaledRows sizes) :=
      ⟨⟨t⟩, fun other => by
        apply Subtype.ext
        funext j
        apply Subtype.ext
        ext i
        change i ∈ (other.val j).val ↔ i ∈ s
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hi
          have hpos : (1 : ℕ) ≤ ∑ k, if i ∈ (other.val k).val then 1 else 0 := by
            simpa only [ite_eq_left hi] using
              (Finset.single_le_sum (f := fun k => if i ∈ (other.val k).val then 1 else 0)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
          rw [incidenceTable_row_sum] at hpos
          by_contra hne
          have hz : rows i = 0 := by have hi' := h i; omega
          simp [scaledRows, hz] at hpos
        · intro hi
          by_contra hnot
          have hlt : (∑ k, if i ∈ (other.val k).val then 1 else 0) < ∑ _k : ι, (1 : ℕ) :=
            Finset.sum_lt_sum (fun k _ => by split <;> decide)
              ⟨j, Finset.mem_univ j, by simp [hnot]⟩
          rw [incidenceTable_row_sum] at hlt
          simp [scaledRows, hi, r] at hlt⟩
    exact Fintype.card_unique
  · rw [ite_eq_right h]
    exact Fintype.card_eq_zero_iff.mpr ⟨fun t => h (hbound t)⟩

private def scaleIncidenceTable (r : ℕ) {rows : σ → ℕ} {sizes : ι → ℕ}
    (t : IncidenceTable rows sizes) : ScaledIncidenceTable r rows sizes := by
  let bit (i : σ) (j : ι) : ℕ := if i ∈ (t.val j).val then 1 else 0
  have hrow (i : σ) : ∑ j, bit i j = rows i := incidenceTable_row_sum t i
  have hcol (j : ι) : ∑ i, bit i j = sizes j :=
    (sum_incidenceColumn (t.val j).val).trans (t.val j).property
  have hle (i : σ) (j : ι) : bit i j ≤ rows i := by
    rw [← hrow]
    exact Finset.single_le_sum (f := bit i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  let A (i : σ) (j : ι) : Fin (r * rows i + 1) :=
    ⟨r * bit i j, Nat.lt_succ_of_le (Nat.mul_le_mul_left r (hle i j))⟩
  refine ⟨⟨A, ?_, ?_⟩, ?_⟩
  · intro i
    change (∑ j, r * bit i j) = r * rows i
    rw [← Finset.mul_sum, hrow]
  · intro j
    change (∑ i, r * bit i j) = r * sizes j
    rw [← Finset.mul_sum, hcol]
  · intro j i
    change r * bit i j = 0 ∨ r * bit i j = r
    by_cases h : i ∈ (t.val j).val <;> simp [bit, h]

private def incidenceColumnSupport {r : ℕ} {rows : σ → ℕ} {sizes : ι → ℕ}
    (A : ScaledIncidenceTable r rows sizes) (j : ι) : Finset σ :=
  Finset.univ.filter fun i => A.val.column j i = r

private theorem column_eq_scaled_indicator {r : ℕ} {rows : σ → ℕ} {sizes : ι → ℕ}
    (A : ScaledIncidenceTable r rows sizes) (j : ι) (i : σ) :
    r * (if i ∈ incidenceColumnSupport A j then 1 else 0) = A.val.column j i := by
  by_cases h : A.val.column j i = r
  · simp [incidenceColumnSupport, h]
  · simpa only [incidenceColumnSupport, Finset.mem_filter, Finset.mem_univ, true_and, h,
      ite_false, mul_zero] using ((A.property j i).resolve_right h).symm

private def unscaleIncidenceTable {r : ℕ} (hr : 0 < r) {rows : σ → ℕ} {sizes : ι → ℕ}
    (A : ScaledIncidenceTable r rows sizes) : IncidenceTable rows sizes := by
  let t : IncidenceColumns σ sizes := fun j => ⟨incidenceColumnSupport A j, by
    apply Nat.eq_of_mul_eq_mul_left hr
    rw [← sum_incidenceColumn, Finset.mul_sum]
    simp only [column_eq_scaled_indicator]
    exact A.val.property.2 j⟩
  refine ⟨t, ?_⟩
  ext i
  change incidenceExponents t i = rows i
  apply Nat.eq_of_mul_eq_mul_left hr
  rw [incidenceExponents_apply, Finset.mul_sum]
  change (∑ j, r * (if i ∈ incidenceColumnSupport A j then 1 else 0)) = r * rows i
  simp only [column_eq_scaled_indicator]
  exact A.val.property.1 i

private def scaledIncidenceTableEquiv {r : ℕ} (hr : 0 < r) (rows : σ → ℕ) (sizes : ι → ℕ) :
    ScaledIncidenceTable r rows sizes ≃ IncidenceTable rows sizes where
  toFun := unscaleIncidenceTable hr
  invFun := scaleIncidenceTable r
  left_inv A := by
    apply Subtype.ext
    apply Subtype.ext
    funext i j
    apply Fin.ext
    exact column_eq_scaled_indicator A j i
  right_inv t := by
    apply Subtype.ext
    funext j
    apply Subtype.ext
    ext i
    change i ∈ incidenceColumnSupport (scaleIncidenceTable r t) j ↔ i ∈ (t.val j).val
    simp only [incidenceColumnSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    change r * (if i ∈ (t.val j).val then 1 else 0) = r ↔ i ∈ (t.val j).val
    by_cases h : i ∈ (t.val j).val <;> simp [h, hr.ne]

/-- When a column factor vanishes outside entries zero and `r` and is
constant on that support, the matrix sum reduces to an incidence count. -/
def HoweGermTraceTablesStatement : Prop :=
  ∀ (σ : Type u) (ι : Type v) [Fintype σ] [Fintype ι] (R : Type w) [CommSemiring R]
    (r : ℕ), 0 < r →
  ∀ (rows : σ → ℕ) (sizes : ι → ℕ) (weight : ι → (σ → ℕ) → R) (value : ι → R),
    (∀ (A : MarginTable (fun i => r * rows i) (fun j => r * sizes j)) j,
      (∀ i, A.column j i = 0 ∨ A.column j i = r) → weight j (A.column j) = value j) →
    (∀ (A : MarginTable (fun i => r * rows i) (fun j => r * sizes j)) j,
      (¬ ∀ i, A.column j i = 0 ∨ A.column j i = r) → weight j (A.column j) = 0) →
    (∑ A : MarginTable (fun i => r * rows i) (fun j => r * sizes j),
      ∏ j, weight j (A.column j)) =
      (incidenceCount sizes (Finsupp.equivFunOnFinite.symm rows) : R) * ∏ j, value j

/-- Restrict the sum to tables with surviving columns, then divide their
entries by `r` to recover the zero-one tables. -/
theorem howeGermTraceTables : HoweGermTraceTablesStatement.{u, v, w} := by
  intro σ ι _ _ R _ r hr rows sizes weight value hvalue hzero
  let surviving (A : MarginTable (fun i => r * rows i) (fun j => r * sizes j)) : Prop :=
    ∀ j i, A.column j i = 0 ∨ A.column j i = r
  calc
    (∑ A : MarginTable (fun i => r * rows i) (fun j => r * sizes j),
        ∏ j, weight j (A.column j)) =
        ∑ A ∈ Finset.univ.filter surviving, ∏ j, weight j (A.column j) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro A _ hA
      have hbad : ¬ ∀ j i, A.column j i = 0 ∨ A.column j i = r := by simpa [surviving] using hA
      obtain ⟨j, hj⟩ := not_forall.mp hbad
      exact Finset.prod_eq_zero (Finset.mem_univ j) (hzero A j hj)
    _ = ∑ A : ScaledIncidenceTable r rows sizes, ∏ j, weight j (A.val.column j) := by
      exact Finset.sum_subtype (p := surviving) (Finset.univ.filter surviving)
        (fun A => by simp) (fun A => ∏ j, weight j (A.column j))
    _ = ∑ _t : IncidenceTable rows sizes, ∏ j, value j := by
      apply Fintype.sum_equiv (scaledIncidenceTableEquiv hr rows sizes)
      intro A
      exact Finset.prod_congr rfl fun j _ => hvalue A.val j (A.property j)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, incidenceCount_eq_card]

end Langlands.BaseChange
