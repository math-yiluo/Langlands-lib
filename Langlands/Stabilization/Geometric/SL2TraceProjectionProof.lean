import Langlands.Stabilization.Geometric.SL2TraceProjection
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Separating the two central unipotent translates in split `SL₂` -/

set_option autoImplicit false

open scoped MatrixGroups
open Langlands.HarmonicAnalysis

universe u

namespace Langlands.Stabilization.Geometric

/-- The cutoff at trace `2` separates the central translates on any test space
restricted by support and by distributions carried by individual trace fibres. -/
theorem sl2TraceProjection (F : Type u) [NormedField F] [CharZero F] [IsUltrametricDist F] :
    SL2TraceProjectionStatement F := by
  classical
  let V := (fun x : SL(2, F) => x.val.trace) ⁻¹' Metric.ball (2 : F) ‖(4 : F)‖
  have htrace : Continuous (fun x : SL(2, F) => x.val.trace) := by
    simp only [Matrix.trace_fin_two]
    fun_prop
  have hV : IsClopen V := (IsUltrametricDist.isClopen_ball _ _).preimage htrace
  let P := SchwartzBruhat.cutoff hV
  have hP (f : SchwartzBruhat SL(2, F)) (x : SL(2, F)) :
      P f x = if ‖x.val.trace - 2‖ < ‖(4 : F)‖ then f x else 0 := by
    simp only [P, SchwartzBruhat.cutoff_apply, Set.indicator_apply, V, Set.mem_preimage,
      Metric.mem_ball, dist_eq_norm]
  have hfibre (t : F) (D : Distribution SL(2, F))
      (hD : D ∈ Distribution.supportedOn {x : SL(2, F) | x.val.trace = t}) :
      D.comp P = if ‖t - 2‖ < ‖(4 : F)‖ then D else 0 := by
    rw [Distribution.mem_supportedOn_iff] at hD
    split_ifs with ht
    · apply LinearMap.ext
      intro f
      change D (P f) = D f
      rw [← sub_eq_zero, ← map_sub]
      apply hD
      intro x hx
      change x.val.trace = t at hx
      change P f x - f x = 0
      rw [hP, hx, ite_eq_left ht, sub_self]
    · apply LinearMap.ext
      intro f
      change D (P f) = 0
      apply hD
      intro x hx
      change x.val.trace = t at hx
      rw [hP, hx, ite_eq_right ht]
  have hplus (D : Distribution SL(2, F))
      (hD : D ∈ Distribution.supportedOn {x : SL(2, F) | IsNilpotent (x.val - 1)}) :
      D.comp P = D := by
    have hsub : {x : SL(2, F) | IsNilpotent (x.val - 1)} ⊆
        {x : SL(2, F) | x.val.trace = 2} := by
      intro x hx
      have h := (Matrix.isNilpotent_trace_of_isNilpotent hx).eq_zero
      simpa [Matrix.trace_sub, sub_eq_zero] using h
    have h4 : 0 < ‖(4 : F)‖ := norm_pos_iff.mpr (by norm_num)
    simpa [h4] using hfibre 2 D (Distribution.supportedOn_mono hsub hD)
  have hminus (D : Distribution SL(2, F))
      (hD : D ∈ Distribution.supportedOn {x : SL(2, F) | IsNilpotent (x.val + 1)}) :
      D.comp P = 0 := by
    have hsub : {x : SL(2, F) | IsNilpotent (x.val + 1)} ⊆
        {x : SL(2, F) | x.val.trace = -2} := by
      intro x hx
      have h := (Matrix.isNilpotent_trace_of_isNilpotent hx).eq_zero
      simpa [Matrix.trace_add, add_eq_zero_iff_eq_neg] using h
    have hd : (-2 : F) - 2 = -4 := by ring
    simpa [hd] using hfibre (-2) D (Distribution.supportedOn_mono hsub hD)
  refine ⟨P, hP, ?_, hfibre, hplus, hminus, ?_⟩
  · apply LinearMap.ext
    intro f
    exact SchwartzBruhat.cutoff_eq_self hV (P f) fun _ hx =>
      SchwartzBruhat.mem_of_cutoff_ne_zero hV f hx
  · intro U B hB tests D hD E hE hsum f hf
    have hPf : P f ∈ tests := by
      refine ⟨Set.Subset.trans ?_ hf.1, ?_⟩
      · apply closure_mono
        change Function.support (V.indicator (f : SL(2, F) → ℂ)) ⊆ _
        rw [Set.support_indicator]
        exact Set.inter_subset_right
      · intro T hT
        obtain ⟨t, ht⟩ := hB T hT
        change (T.comp P) f = 0
        rw [hfibre t T ht]
        split
        · exact hf.2 T hT
        · rfl
    have hDf := hsum (P f) hPf
    change (D.comp P) f + (E.comp P) f = 0 at hDf
    rw [hplus D hD, hminus E hE, LinearMap.zero_apply, add_zero] at hDf
    exact ⟨hDf, by simpa only [hDf, zero_add] using hsum f hf⟩

end Langlands.Stabilization.Geometric
