import Langlands.Endoscopy.LieKernel.CartanSaturation
import Langlands.Endoscopy.LieKernel.CartanSaturationCenterProof
import Langlands.Endoscopy.LieKernel.CartanSaturationNilpotentProof
import Langlands.Endoscopy.LieKernel.CartanSaturationNonNilpotentProof
import Langlands.Endoscopy.LieKernel.CartanSliceChartProof
import Langlands.Endoscopy.LieTrace.IntegralSl2WeightsProof
import Langlands.Endoscopy.LieTrace.NormalSliceProof

/-! # A compact volume bound for Cartan saturations by induction on dimension -/

namespace Langlands.Endoscopy.LieKernel
open LieAlgebra MeasureTheory Set Filter Module CartanSaturation
open scoped _root_.Topology NNReal ENNReal

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma bound_of_local {L : Type v} [LieRing L] [LieAlgebra F L]
    [TopologicalSpace L] [MeasurableSpace L]
    {T : Submodule F L} {μ : Measure L} {ν : Measure T} {K : Set L} (hK : IsCompact K)
    (h : ∀ z : L, ∃ U ∈ 𝓝 z, Bound T μ ν U) : Bound T μ ν K := by
  refine hK.induction_on (p := Bound T μ ν) ?_ ?_ ?_ ?_
  · exact ⟨0, by simp⟩
  · rintro U V hs ⟨C, hC⟩
    exact ⟨C, fun B δ hB =>
      (measure_mono (inter_subset_inter hs (Subset.refl _))).trans (hC B δ hB)⟩
  · rintro U V ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D, fun B δ hB => ?_⟩
    rw [ENNReal.coe_add, add_mul, add_mul, union_inter_distrib_right]
    exact (measure_union_le _ _).trans (add_le_add (hC B δ hB) (hD B δ hB))
  · intro z _
    obtain ⟨U, hU, hbound⟩ := h z
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, hbound⟩

private theorem compactBound_of_finrank [CharZero F] (n : ℕ) :
    ∀ {L : Type v} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
      [HasCentralRadical F L] [TopologicalSpace L] [IsModuleTopology F L]
      [MeasurableSpace L] [BorelSpace L], finrank F L = n → CompactBound F L := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L _ _ _ _ _ _ _ _ hn
    have smaller : ∀ {H : Type v} [LieRing H] [LieAlgebra F H] [FiniteDimensional F H]
        [HasCentralRadical F H] [TopologicalSpace H] [IsModuleTopology F H]
        [MeasurableSpace H] [BorelSpace H], finrank F H < finrank F L → CompactBound F H := by
      intro H _ _ _ _ _ _ _ _ hdim
      exact ih (finrank F H) (hdim.trans_eq hn) rfl
    by_cases hc : LieAlgebra.center F L = ⊥
    · have : HasTrivialRadical F L := ⟨radical_eq_center.trans hc⟩
      intro T hT μ _ ν _ K hK
      have hslice : SliceChart T μ := fun z W hW => (chart T).2 μ z _ W le_rfl hW
      apply bound_of_local hK
      exact nilpotentDescent LieTrace.normalSlice LieTrace.integralSl2Weights T hT μ ν hslice
        (nonNilpotent chart smaller T hT μ ν)
    · refine centerDescent hc ?_
      intro D _ _ _ _ _ _ _ _ hdim
      have : HasCentralRadical F D := hasCentralRadical_of_radical_le F D (by
        rw [radical_eq_bot]
        exact bot_le)
      exact smaller hdim

/-- Compact uniformity of the saturation estimate for all algebras with central radical. -/
theorem cartanSaturation : CartanSaturationStatement.{u,v} := by
  intro F _ _ _ _ _ L _ _ _ _ _ _ _ _ T hT μ _ ν _ K hK
  obtain ⟨C, hC⟩ := compactBound_of_finrank (F := F) (L := L) (finrank F L) rfl T hT μ ν K hK
  refine ⟨C, fun B hB δ hδ hreg => ?_⟩
  refine le_trans (measure_mono (inter_subset_inter (Subset.refl K) ?_))
    (hC B δ ⟨hB, hδ, hreg⟩)
  rintro z ⟨y, hy, e, he, hey⟩
  exact ⟨y.val, ⟨y, hy, rfl⟩, e, he, hey⟩

end Langlands.Endoscopy.LieKernel
