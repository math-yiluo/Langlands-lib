import Langlands.BaseChange.CyclicJacquetCompactOrderSlice
import Langlands.BaseChange.CyclicRotationTableScaling
import Langlands.BaseChange.CyclicSteinbergRotationVanishing

/-! # Scaling in the compact order-slice sum -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear Geometric MinimalRepresentativeTables RotationCosetTables
  CyclicRotationTableScaling Classical

set_option allowUnsafeReducibility true in
attribute [local reducible] scaleShape

local instance {n : ℕ} : Fintype (BlockShape n) := Fintype.ofFinite _

/-- The finite alternating sum in the compact cyclic order-slice formula. -/
def cyclicOrderSliceSum {m : ℕ} (C : BlockShape (m + 1)) (q n r : ℕ) (v : ℤ) : ℂ :=
  ∑ B : BlockShape (m + 1), (-1 : ℂ) ^ B.cuts.card *
    ∑ w : MinimalRepresentatives B C, ∑ k ∈ parahoricOrderSliceObtuseOrders B v,
      cyclicOrderSliceTerm B C w (fun i => (k i).val) q n r

private theorem tableSupport_iff {m : ℕ} {B C : BlockShape (m + 1)}
    (w : MinimalRepresentatives B C) (r : ℕ) :
    (∀ i j, (parahoricOrderSliceBlockShape B C w i).size j = r) ↔
      ∀ j i, (tablesEquiv B C w).1 j i = 0 ∨ (tablesEquiv B C w).1 j i = r := by
  have hcol (i : Fin B.length) :
      (∀ j, (parahoricOrderSliceBlockShape B C w i).size j = r) ↔
        ∀ j, (tablesEquiv B C w).1 j i = 0 ∨ (tablesEquiv B C w).1 j i = r := by
    change (∀ j, (ChainCosetCompression.levelShape
      (fun a => DiagonalChainCoset.compositionJumps C (w.val (B.index i a)))).size j = r) ↔ _
    rw [restrictedJumps_eq_stepJumps w.2 i]
    let c (j : Fin C.length) := (tablesEquiv B C w).1 j i
    let hc : ∑ j, c j = B.size i := (tablesEquiv B C w).2.2 i
    change (∀ j, (genShape c hc).size j = r) ↔ ∀ j, c j = 0 ∨ c j = r
    constructor
    · intro h j
      by_cases hj : c j = 0
      · exact Or.inl hj
      · let l := (genShapeIndex c hc).symm ⟨j, Nat.pos_of_ne_zero hj⟩
        apply Or.inr
        calc
          c j = (genShape c hc).size l := by
            rw [genShapeIndex_size, show genShapeIndex c hc l = ⟨j, Nat.pos_of_ne_zero hj⟩
              from (genShapeIndex c hc).apply_symm_apply _]
          _ = r := h l
    · intro h j
      rw [genShapeIndex_size]
      exact (h (genShapeIndex c hc j).val).resolve_left (genShapeIndex c hc j).property.ne'
  exact (forall_congr' hcol).trans forall_comm

private def tableCount {m : ℕ} (B C : BlockShape (m + 1)) (r : ℕ) : ℕ :=
  (Finset.univ.filter fun w : MinimalRepresentatives B C =>
    ∀ i j, (parahoricOrderSliceBlockShape B C w i).size j = r).card

private theorem tableCount_eq {m : ℕ} (B C : BlockShape (m + 1)) (r : ℕ) :
    tableCount B C r =
      (Finset.univ.filter fun a : Tables C B => ∀ j i, a.1 j i = 0 ∨ a.1 j i = r).card := by
  rw [tableCount, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr ((tablesEquiv B C).subtypeEquiv fun w => tableSupport_iff w r)

private theorem tableCount_scale {m n r : ℕ} (h : r * (n + 1) = m + 1) (hr : 0 < r)
    (B C : BlockShape (n + 1)) :
    tableCount (scaleShape B r (m + 1) h hr) (scaleShape C r (m + 1) h hr) r =
      tableCount B C 1 := by
  rw [tableCount_eq, tableCount_eq]
  have hs : ∀ a : Tables C B,
      (∀ j i, a.1 j i = 0 ∨ a.1 j i = 1) ↔ ∀ j i, a.1 j i ≤ 1 := by
    intro a
    exact forall_congr' fun j => forall_congr' fun i => by omega
  simp only [hs]
  generalize he : m + 1 = N at h ⊢
  subst N
  -- The table data depend on the block sizes, which are independent of the ambient rank proof.
  exact card_scaledBinaryTables C B hr

/-- An indivisible test block precludes every term of the cyclic compact trace sum. -/
theorem cyclicOrderSliceSum_eq_zero_of_not_dvd {m : ℕ} (C : BlockShape (m + 1))
    (q n r : ℕ) (v : ℤ) (hC : ¬ ∀ j, r ∣ C.size j) :
    cyclicOrderSliceSum C q n r v = 0 := by
  unfold cyclicOrderSliceSum
  refine Finset.sum_eq_zero fun B _ => mul_eq_zero_of_right _ ?_
  refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun k _ => ?_
  apply ite_eq_right
  intro hs
  apply hC
  intro j
  rw [← (tablesEquiv B C w).2.1 j]
  exact Finset.dvd_sum fun i _ =>
    ((tableSupport_iff w r).mp (fun l => (hs l).2.2) j i).elim
      (fun h => h ▸ dvd_zero r) (fun h => h ▸ dvd_refl r)

private theorem obtuseOrders_scale {n N r : ℕ} (h : r * n = N) (hr : 0 < r)
    (B : BlockShape n) (k : Fin B.length → ℤ) :
    (fun i => (r : ℤ) * k i) ∈ compactJacquetObtuseOrders (scaleShape B r N h hr) ↔
      k ∈ compactJacquetObtuseOrders B := by
  subst N
  let S := scaleShape B r (r * n) rfl hr
  have hq : (0 : ℚ) < r := by exact_mod_cast hr
  have hmean : compactJacquetSlopeMean S (fun i => (r : ℤ) * k i) =
      compactJacquetSlopeMean B k := by
    change (∑ i : Fin B.length, (((r : ℤ) * k i : ℤ) : ℚ)) / ((r * n : ℕ) : ℚ) =
      (∑ i : Fin B.length, (k i : ℚ)) / n
    simp only [Int.cast_mul, Int.cast_natCast, ← Finset.mul_sum, Nat.cast_mul,
      mul_div_mul_left _ _ hq.ne']
  have hterm (i : Fin B.length) :
      (S.size i : ℚ) * compactJacquetCenteredSlope S (fun l => (r : ℤ) * k l) i =
        (r : ℚ) * ((B.size i : ℚ) * compactJacquetCenteredSlope B k i) := by
    rw [blockSize_mul_compactJacquetCenteredSlope, blockSize_mul_compactJacquetCenteredSlope,
      hmean]
    change (((r : ℤ) * k i : ℤ) : ℚ) - ((r * B.size i : ℕ) : ℚ) *
      compactJacquetSlopeMean B k = _
    push_cast
    ring
  have hp (j : ℕ) :
      slopePartialSum (fun i : Fin B.length =>
        (S.size i : ℚ) * compactJacquetCenteredSlope S (fun l => (r : ℤ) * k l) i) j =
      (r : ℚ) * slopePartialSum (fun i =>
        (B.size i : ℚ) * compactJacquetCenteredSlope B k i) j := by
    unfold slopePartialSum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hterm i
  have hp' (j : ℕ) :
      (0 < slopePartialSum (fun i : Fin B.length =>
        (S.size i : ℚ) * compactJacquetCenteredSlope S (fun l => (r : ℤ) * k l) i) j) ↔
      0 < slopePartialSum (fun i => (B.size i : ℚ) * compactJacquetCenteredSlope B k i) j := by
    rw [hp, mul_pos_iff_of_pos_left hq]
  exact forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun _ => hp' j

private def scaleSliceOrders {n N r : ℕ} (h : r * n = N) (hr : 0 < r)
    (B : BlockShape n) (a : ℕ) (k : Fin B.length → Fin ((a : ℤ).toNat + 1)) :
    Fin (scaleShape B r N h hr).length → Fin (((r * a : ℕ) : ℤ).toNat + 1) :=
  fun i => ⟨r * (k i).val, by
    have hi : (k i).val < a + 1 := (k i).isLt
    change r * (k i).val < r * a + 1
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left r (Nat.le_of_lt_succ hi))⟩

private theorem scaleSliceOrders_mem {n N r : ℕ} (h : r * n = N) (hr : 0 < r)
    (B : BlockShape n) (a : ℕ) (k : Fin B.length → Fin ((a : ℤ).toNat + 1)) :
    scaleSliceOrders h hr B a k ∈
        parahoricOrderSliceObtuseOrders (scaleShape B r N h hr) ((r * a : ℕ) : ℤ) ↔
      k ∈ parahoricOrderSliceObtuseOrders B (a : ℤ) := by
  have he (i : Fin B.length) :
      ((scaleSliceOrders h hr B a k i).val : ℤ) = (r : ℤ) * (k i).val := by
    simp only [scaleSliceOrders, Nat.cast_mul]
  have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [mem_parahoricOrderSliceObtuseOrders, he, ← Finset.mul_sum, Nat.cast_mul,
    mul_right_inj' hr', obtuseOrders_scale h hr]

private theorem scaleSliceOrders_injective {n N r : ℕ} (h : r * n = N) (hr : 0 < r)
    (B : BlockShape n) (a : ℕ) : Function.Injective (scaleSliceOrders h hr B a) := by
  intro k l he
  funext i
  apply Fin.ext
  exact Nat.eq_of_mul_eq_mul_left hr (congrArg Fin.val (congrFun he i))

private theorem exists_scaleSliceOrders {n N r : ℕ} (h : r * n = N) (hr : 0 < r)
    (B : BlockShape n) (a : ℕ)
    (k : Fin (scaleShape B r N h hr).length → Fin (((r * a : ℕ) : ℤ).toNat + 1))
    (hk : ∀ i, r ∣ (k i).val) : ∃ l, scaleSliceOrders h hr B a l = k := by
  have hd (i : Fin B.length) : r * ((k i).val / r) = (k i).val :=
    Nat.mul_div_cancel' (hk i)
  refine ⟨fun i => ⟨(k i).val / r, ?_⟩, ?_⟩
  · have hi : (k i).val < r * a + 1 := (k i).isLt
    change (k i).val / r < a + 1
    rw [← hd i] at hi
    exact Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_left (Nat.le_of_lt_succ hi) hr)
  · funext i
    exact Fin.ext (hd i)

private def sliceOrderWeight {N : ℕ} (B : BlockShape N) (q n r : ℕ)
    (k : Fin B.length → ℕ) : ℂ :=
  (((q : ℝ) ^ (∑ i, (((N : ℝ) - n) / 2 + balancedTargetPrefix r i) * (k i : ℝ)) : ℝ) : ℂ)

private def orderSum {N : ℕ} (B : BlockShape N) (q n r : ℕ) (v : ℤ) : ℂ :=
  ∑ k ∈ (parahoricOrderSliceObtuseOrders B v).filter (fun k => ∀ i, r ∣ (k i).val),
    sliceOrderWeight B q n r (fun i => (k i).val)

private theorem sum_table_orders {m : ℕ} (B C : BlockShape (m + 1)) (q n r : ℕ) (v : ℤ)
    (hB : ∀ i, r ∣ B.size i) :
    (∑ w : MinimalRepresentatives B C, ∑ k ∈ parahoricOrderSliceObtuseOrders B v,
        cyclicOrderSliceTerm B C w (fun i => (k i).val) q n r) =
      (tableCount B C r : ℂ) * orderSum B q n r v := by
  calc
    _ = ∑ w : MinimalRepresentatives B C,
        if ∀ i j, (parahoricOrderSliceBlockShape B C w i).size j = r
          then orderSum B q n r v else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs with hw
      · rw [orderSum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hs : CyclicOrderSliceTermSupport B C w (fun i => (k i).val) r ↔
            ∀ i, r ∣ (k i).val := ⟨fun h i => (h i).2.1, fun h i => ⟨hB i, h i, hw i⟩⟩
        simp only [cyclicOrderSliceTerm, hs, sliceOrderWeight]
      · refine Finset.sum_eq_zero fun k _ => ?_
        exact ite_eq_right fun h => hw fun i => (h i).2.2
    _ = _ := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, tableCount]

private theorem cyclicOrderSliceSum_eq {m : ℕ} (C : BlockShape (m + 1))
    (q n r : ℕ) (v : ℤ) :
    cyclicOrderSliceSum C q n r v =
      ∑ B ∈ Finset.univ.filter (fun B : BlockShape (m + 1) => ∀ i, r ∣ B.size i),
        (-1 : ℂ) ^ B.cuts.card * (tableCount B C r : ℂ) * orderSum B q n r v := by
  rw [cyclicOrderSliceSum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun B _ => ?_
  split_ifs with hB
  · rw [sum_table_orders B C q n r v hB, mul_assoc]
  · have hz (w : MinimalRepresentatives B C) :
        (∑ k ∈ parahoricOrderSliceObtuseOrders B v,
          cyclicOrderSliceTerm B C w (fun i => (k i).val) q n r) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      exact ite_eq_right fun h => hB fun i => (h i).1
    simp only [hz, Finset.sum_const_zero, mul_zero]

private theorem scaleShape_injective {n N r : ℕ} (h : r * n = N) (hr : 0 < r) :
    Function.Injective (fun B : BlockShape n => scaleShape B r N h hr) := by
  intro B B' he
  have hl : B.length = B'.length := congrArg (BlockShape.length (n := N)) he
  refine BlockShape.ext_of_size hl fun i => Nat.eq_of_mul_eq_mul_left hr ?_
  have hs : ∀ (T T' : BlockShape N) (hT : T = T') (j : Fin T.length),
      T.size j = T'.size (Fin.cast (congrArg BlockShape.length hT) j) := by
    intro T T' hT j
    subst T'
    rfl
  exact hs _ _ he i

private theorem exists_scaleShape {n N r : ℕ} (h : r * n = N) (hr : 0 < r) (S : BlockShape N)
    (hS : ∀ i, r ∣ S.size i) : ∃ B, scaleShape B r N h hr = S := by
  subst N
  obtain ⟨B, hB⟩ := exists_scaleShape_of_dvd_size hr S hS
  exact ⟨B, hB.symm⟩

private def scalingFactor (N n q r a : ℕ) : ℂ :=
  (((q : ℝ) ^ (((N : ℝ) - n) / 2 * ((r * a : ℕ) : ℝ)) : ℝ) : ℂ)

private theorem weight_scale {n N r : ℕ} (h : r * n = N) (hr : 0 < r)
    (B : BlockShape n) (q a : ℕ) (hq : 0 < (q : ℝ))
    (k : Fin B.length → Fin ((a : ℤ).toNat + 1))
    (hk : k ∈ parahoricOrderSliceObtuseOrders B (a : ℤ)) :
    sliceOrderWeight (scaleShape B r N h hr) q n r
        (fun i => (scaleSliceOrders h hr B a k i).val) =
      scalingFactor N n q r a * sliceOrderWeight B (q ^ r) n 1 (fun i => (k i).val) := by
  have hprefix (i : Fin B.length) :
      balancedTargetPrefix (C := scaleShape B r N h hr) r i = balancedTargetPrefix (C := B) 1 i := by
    simp only [balancedTargetPrefix, scaleShape, Nat.mul_div_cancel_left _ hr, Nat.div_one]
  have ha : (∑ i, ((k i).val : ℝ)) = a := by
    exact_mod_cast ((mem_parahoricOrderSliceObtuseOrders B).mp hk).1
  simp only [sliceOrderWeight, scalingFactor, scaleSliceOrders, hprefix, sub_self, zero_div,
    zero_add, Nat.cast_mul, Nat.cast_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul hq.le, ← Complex.ofReal_mul, ← Real.rpow_add hq]
  congr 2
  simp only [add_mul, Finset.sum_add_distrib]
  have hp :
      ∑ i, (balancedTargetPrefix 1 i : ℝ) * ((r : ℝ) * (k i).val) =
        (r : ℝ) * ∑ i, (balancedTargetPrefix 1 i : ℝ) * (k i).val := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hp, ← Finset.mul_sum, ← Finset.mul_sum, ha]

private theorem orderSum_scale {n N r : ℕ} (h : r * n = N) (hr : 0 < r)
    (B : BlockShape n) (q a : ℕ) (hq : 0 < (q : ℝ)) :
    orderSum (scaleShape B r N h hr) q n r ((r * a : ℕ) : ℤ) =
      scalingFactor N n q r a * orderSum B (q ^ r) n 1 (a : ℤ) := by
  rw [orderSum, orderSum, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun k _ => scaleSliceOrders h hr B a k) ?_ ?_ ?_ ?_
  · intro k hk
    refine Finset.mem_filter.mpr ⟨(scaleSliceOrders_mem h hr B a k).mpr
      (Finset.mem_filter.mp hk).1, fun i => ?_⟩
    exact dvd_mul_right r (k i).val
  · intro k _ l _ he
    exact scaleSliceOrders_injective h hr B a he
  · intro k hk
    obtain ⟨l, rfl⟩ := exists_scaleSliceOrders h hr B a k (Finset.mem_filter.mp hk).2
    exact ⟨l, Finset.mem_filter.mpr ⟨(scaleSliceOrders_mem h hr B a l).mp
      (Finset.mem_filter.mp hk).1, fun i => one_dvd (l i).val⟩, rfl⟩
  · intro k hk
    exact (weight_scale h hr B q a hq k (Finset.mem_filter.mp hk).1).symm

/-- At total order `r * a`, the cyclic sum with scaled test shape is the
cycle-length-one sum over residue cardinality `q ^ r` times the common
rank-shift factor. -/
def CyclicOrderSliceScalingStatement : Prop :=
  ∀ {m n r : ℕ} (h : r * (n + 1) = m + 1) (hr : 0 < r)
    (C : BlockShape (n + 1)) (q a : ℕ), 0 < (q : ℝ) →
    cyclicOrderSliceSum (scaleShape C r (m + 1) h hr) q (n + 1) r ((r * a : ℕ) : ℤ) =
      scalingFactor (m + 1) (n + 1) q r a * cyclicOrderSliceSum C (q ^ r) (n + 1) 1 (a : ℤ)

theorem cyclicOrderSliceScaling : CyclicOrderSliceScalingStatement := by
  intro m n r h hr C q a hq
  rw [cyclicOrderSliceSum_eq, cyclicOrderSliceSum_eq, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun B _ => scaleShape B r (m + 1) h hr) ?_ ?_ ?_ ?_
  · intro B _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => dvd_mul_right r (B.size i)⟩
  · intro B _ B' _ he
    exact scaleShape_injective h hr he
  · intro B hB
    obtain ⟨B', rfl⟩ := exists_scaleShape h hr B (Finset.mem_filter.mp hB).2
    exact ⟨B', Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => one_dvd (B'.size i)⟩, rfl⟩
  · intro B _
    have hc : (scaleShape B r (m + 1) h hr).cuts.card = B.cuts.card := by
      rw [BlockShape.cuts_card, BlockShape.cuts_card]
    rw [hc, tableCount_scale h hr, orderSum_scale h hr B q a hq]
    ring

end Langlands.BaseChange.CyclicJacquetTableRefinement
