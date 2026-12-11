import Langlands.BaseChange.CompactJacquetCoarseningCancellation
import Langlands.BaseChange.CompactJacquetObtuseChamber

/-! # Cancellation of the compact Jacquet integrals over coarsenings -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear Geometric JacquetLanglands MeasureTheory
open scoped BigOperators

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- The locus with regular single-slope blocks. -/
def compactJacquetRegularSingleSlopeLevi (C : BlockShape n) : Set (C.Levi F) :=
  {m | ∀ k, m k ∈ compactJacquetSingleSlopeSet (C.size k) ∧ IsRegularSemisimple (m k)}

/-- The ordinary and obtuse chamber tests for a fine Levi point and a prescribed
set of retained cuts from the coarse shape. -/
def compactJacquetCoarseningChamber (C B : BlockShape n) : Set (C.Levi F) :=
  compactJacquetRegularSingleSlopeLevi C ∩
    {m | compactJacquetCoarseningCondition C B (fun i => (C.size i : ℚ))
      (compactJacquetCenteredSlope C (compactJacquetBlockOrders C m))}

theorem compactJacquetCutoffChamber_eq_coarseningChamber (B : BlockShape n) (S : BlockRefinement B) :
    compactJacquetCutoffChamber (F := F) B S (compactJacquetObtuseSet B) =
      compactJacquetCoarseningChamber (B.flatten S) B :=
  Set.ext (compactJacquetObtuseChamber B S)

private theorem isOpen_coarseningChamber (C B : BlockShape n) (hBC : B.cuts ⊆ C.cuts) :
    IsOpen (compactJacquetCoarseningChamber (F := F) C B) := by
  obtain ⟨S, rfl⟩ := Aubert.exists_refinement_of_cuts_subset B C hBC
  rw [← compactJacquetCutoffChamber_eq_coarseningChamber B S]
  apply IsOpen.inter
  · apply (isClopen_compactJacquetObtuseSet (F := F) B).isOpen.preimage
    exact continuous_subtype_val.comp (flattenedLeviEquivContinuous F B S).continuous
  · apply IsOpen.preimage (flattenedLeviProductEquivContinuous F B S).continuous
    exact isOpen_set_pi Set.finite_univ fun i _ => isOpen_compactJacquetRegularLeviChamber (S i)

private theorem coarseningChamber_eq_of_no_cuts (C B : BlockShape n) (hC : C.cuts = ∅) :
    compactJacquetCoarseningChamber (F := F) C B = compactJacquetRegularSingleSlopeLevi C := by
  have : IsEmpty (Fin (C.length - 1)) := by
    rw [← C.cuts_card, hC, Finset.card_empty]
    infer_instance
  simp [compactJacquetCoarseningChamber, compactJacquetCoarseningCondition]

variable {r : ℕ} (C : BlockShape (r + 1))
  [MeasurableSpace (C.Levi F)] [BorelSpace (C.Levi F)] (μ : Measure (C.Levi F))

/-- After integrating the signed coarsening indicators, the only surviving fine
shape is the single block, with its regular single-slope locus. -/
def CompactJacquetCoarseningIntegralStatement
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r : ℕ} (C : BlockShape (r + 1)) [MeasurableSpace (C.Levi F)] [BorelSpace (C.Levi F)]
    (μ : Measure (C.Levi F)) : Prop :=
  letI : Fintype (BlockShape (r + 1)) := Fintype.ofFinite _
  ∀ (g : C.Levi F → ℂ), Integrable g μ →
    (∑ B : {B : BlockShape (r + 1) // B.cuts ⊆ C.cuts},
      (-1 : ℂ) ^ B.val.cuts.card * ∫ m in compactJacquetCoarseningChamber C B.val, g m ∂μ) =
    if C.cuts = ∅ then ∫ m in compactJacquetRegularSingleSlopeLevi C, g m ∂μ else 0

set_option maxHeartbeats 800000 in
theorem compactJacquetCoarseningIntegral : CompactJacquetCoarseningIntegralStatement C μ := by
  classical
  let : Fintype (BlockShape (r + 1)) := Fintype.ofFinite _
  intro g hg
  let Coarse := {B : BlockShape (r + 1) // B.cuts ⊆ C.cuts}
  let R := compactJacquetRegularSingleSlopeLevi (F := F) C
  let U (B : Coarse) := compactJacquetCoarseningChamber (F := F) C B.val
  let ψ (B : Coarse) (m : C.Levi F) := (-1 : ℂ) ^ B.val.cuts.card * (U B).indicator g m
  have hU (B : Coarse) : MeasurableSet (U B) := (isOpen_coarseningChamber C B.val B.property).measurableSet
  have hInt (B : Coarse) : Integrable (ψ B) μ := (hg.indicator (hU B)).const_mul _
  have hsum : (∑ B : Coarse, (-1 : ℂ) ^ B.val.cuts.card * ∫ m in U B, g m ∂μ) =
      ∫ m, ∑ B : Coarse, ψ B m ∂μ := by
    rw [integral_finsetSum _ (fun B _ => hInt B)]
    apply Finset.sum_congr rfl
    intro B _
    dsimp only [ψ]
    rw [integral_const_mul, integral_indicator (hU B)]
  have hpoint (m : C.Levi F) : (∑ B : Coarse, ψ B m) =
      if C.cuts = ∅ then R.indicator g m else 0 := by
    by_cases hm : m ∈ R
    · let w : Fin C.length → ℚ := fun i => (C.size i : ℚ)
      let x := compactJacquetCenteredSlope C (compactJacquetBlockOrders C m)
      have hw (i : Fin C.length) : 0 < w i := by
        change (0 : ℚ) < (C.size i : ℚ)
        exact_mod_cast C.positive i
      have hx : ∑ i, w i * x i = 0 :=
        sum_blockSize_mul_compactJacquetCenteredSlope C (Nat.succ_pos r) _
      have htest (B : Coarse) : m ∈ U B ↔ compactJacquetCoarseningCondition C B.val w x :=
        ⟨fun h => h.2, fun h => ⟨hm, h⟩⟩
      calc
        _ = ((∑ B : Coarse, if compactJacquetCoarseningCondition C B.val w x
              then (-1 : ℤ) ^ B.val.cuts.card else 0 : ℤ) : ℂ) * g m := by
          rw [Int.cast_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro B _
          by_cases h : compactJacquetCoarseningCondition C B.val w x
          · simp [ψ, ite_eq_left h, Set.indicator_of_mem ((htest B).mpr h)]
          · simp [ψ, ite_eq_right h, Set.indicator_of_notMem (fun hu => h ((htest B).mp hu))]
        _ = _ := by
          rw [compactJacquetCoarseningCancellation C w x hw hx]
          split_ifs <;> simp [Set.indicator_of_mem hm]
    · have hnot (B : Coarse) : m ∉ U B := fun h => hm h.1
      simp [ψ, Set.indicator_of_notMem hm, Set.indicator_of_notMem (hnot _)]
  rw [hsum]
  by_cases hC : C.cuts = ∅
  · have hR : MeasurableSet R := by
      change MeasurableSet (compactJacquetRegularSingleSlopeLevi C)
      rw [← coarseningChamber_eq_of_no_cuts (F := F) C C hC]
      exact hU ⟨C, Finset.Subset.rfl⟩
    rw [ite_eq_left hC, ← integral_indicator hR]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun m => (hpoint m).trans (ite_eq_left hC)))
  · rw [ite_eq_right hC, ← integral_zero (α := C.Levi F) (G := ℂ) (μ := μ)]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun m => (hpoint m).trans (ite_eq_right hC)))

end Langlands.BaseChange
