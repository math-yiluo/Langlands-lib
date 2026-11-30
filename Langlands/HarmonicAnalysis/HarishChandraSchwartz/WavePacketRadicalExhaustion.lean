import Langlands.HarmonicAnalysis.HarishChandraSchwartz.WavePacketConstantTermLimits
import Langlands.Representation.Jacquet.IwahoriContraction
import Langlands.Group.HaarModulus

/-! # Exhaustion of the radical integral at a contracting Iwahori level -/

noncomputable section

open Filter MeasureTheory Topology
open scoped NNReal ENNReal

namespace Langlands.HarishChandraSchwartz

open Langlands.Jacquet

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {U M V : Subgroup G} [MeasurableSpace U] [BorelSpace U]
  (hU : IsClosed (U : Set G)) (hMU : M ≤ Subgroup.normalizer (U : Set G))
  {H : OpenSubgroup G} (a : M) (h : IsIwahoriContraction H U M V (a : G))
  (measure : Measure U) [measure.IsHaarMeasure] [measure.Regular]

include h in
/-- The expanded traces in VI.4.1 exhaust the actual radical. After conjugating
back to the original trace, the integrals carry the inverse power of its Haar modulus. -/
theorem tendsto_radicalIntegral_of_iwahoriContraction
    {f : U → ℂ} (hf : Integrable f measure) :
    let δ := HaarModulus.closedRestrictCharacter U hU M hMU
    let expand (n : ℕ) := HaarModulus.normalizerConj U (Subgroup.inclusion hMU (a ^ n)⁻¹)
    Tendsto (fun n => (((δ a : ℝ≥0) : ℝ) ^ n)⁻¹ •
      ∫ u in {u : U | (u : G) ∈ H}, f (expand n u) ∂measure)
      atTop (𝓝 (∫ u, f u ∂measure)) := by
  dsimp only
  borelize (↥U)
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let δ := HaarModulus.closedRestrictCharacter U hU M hMU
  let anchor (n : ℕ) := Subgroup.inclusion hMU (a ^ n)⁻¹
  let e (n : ℕ) := (HaarModulus.normalizerConj U (anchor n)).toHomeomorph.toMeasurableEquiv
  let c (n : ℕ) : ℝ≥0∞ := (((δ a : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞)
  let D : Set U := {u : U | (u : G) ∈ H}
  have hD : MeasurableSet D := (H.isOpen.preimage continuous_subtype_val).measurableSet
  have hc0 (n : ℕ) : c n ≠ 0 := ENNReal.coe_ne_zero.mpr (pow_ne_zero _ (δ a).ne_zero)
  have hctop (n : ℕ) : c n ≠ ∞ := ENNReal.coe_ne_top
  have hmap (n : ℕ) : Measure.map (e n) measure = c n • measure := by
    have hs := HaarModulus.normalizerCharacter_smul_map U (anchor n) measure
    have hz : HaarModulus.normalizerCharacter U (anchor n) = (δ a ^ n)⁻¹ := by
      change δ ((a ^ n)⁻¹) = _
      rw [map_inv, map_pow]
    rw [hz] at hs
    have he := congrArg (((δ a ^ n : ℝ≥0ˣ) : ℝ≥0) • ·) hs
    rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul] at he
    exact he
  have hmem (n : ℕ) (u : U) : u ∈ e n '' D ↔ (a : G) ^ n * (u : G) * ((a : G) ^ n)⁻¹ ∈ H := by
    have hconj : ((e n).symm u : G) = (a : G) ^ n * (u : G) * ((a : G) ^ n)⁻¹ := by
      change (((HaarModulus.normalizerConj U (anchor n)).symm u : U) : G) = _
      simp [anchor]
    rw [← hconj]
    constructor
    · rintro ⟨v, hv, rfl⟩
      change (v : G) ∈ H at hv
      simpa only [MeasurableEquiv.symm_apply_apply] using hv
    · intro hu
      exact ⟨(e n).symm u, hu, (e n).apply_symm_apply u⟩
  have hmono : Monotone (fun n => e n '' D) := by
    intro n k hnk u hu
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnk
    have h0 := (hmem n u).mp hu
    have hnormal : (a : G) ^ n ∈ Subgroup.normalizer (U : Set G) := pow_mem (hMU a.property) n
    have h1 := (Subgroup.mem_normalizer_iff.mp hnormal (u : G)).mp u.property
    apply (hmem (n + j) u).mpr
    have he : (a : G) ^ (n + j) * (u : G) * ((a : G) ^ (n + j))⁻¹ =
        (a : G) ^ j * ((a : G) ^ n * (u : G) * ((a : G) ^ n)⁻¹) * ((a : G) ^ j)⁻¹ := by group
    rw [he]
    exact (h.upper_pow j _ ⟨h0, h1⟩).1
  have hcover : ⋃ n, e n '' D = Set.univ := by
    apply Set.eq_univ_of_forall
    intro u
    obtain ⟨n, hn⟩ := h.exhaust u u.property
    exact Set.mem_iUnion.mpr ⟨n, (hmem n u).mpr hn⟩
  have hlim := tendsto_inv_mul_setIntegral_comp hf hD e c hc0 hctop hmap hmono hcover
  refine hlim.congr' (Filter.Eventually.of_forall fun n => ?_)
  change (c n).toReal⁻¹ • (∫ u in D, f
    (HaarModulus.normalizerConj U (anchor n) u) ∂measure) =
    (((δ a : ℝ≥0) : ℝ) ^ n)⁻¹ • (∫ u in D, f
      (HaarModulus.normalizerConj U (anchor n) u) ∂measure)
  simp only [c, ENNReal.coe_toReal, NNReal.coe_pow]

end Langlands.HarishChandraSchwartz
