import Langlands.Endoscopy.LieKernel.OrbitalTruncation
import Langlands.Endoscopy.LieKernel.AdjointOverlapLines
import Langlands.Endoscopy.LieKernel.AdjointOverlapTube
import Langlands.Endoscopy.LieKernel.AdjointOverlapVolume

/-! # Uniform geometric decay of adjoint overlaps near the singular locus -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology Metric
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances ENNReal
open AdjointOverlap

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

set_option maxHeartbeats 2400000 in
/-- Clopen cutoffs with periods `a^n M` and a uniform, summable double coset estimate. -/
theorem adjointOverlap : AdjointOverlapStatement.{u} := by
  intro F _ _ _ _ _ G _ _ hG dg dx hdx a ha ha0
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : IsTopologicalAddGroup (Space G) := IsModuleTopology.isTopologicalAddGroup F _
  have : ContinuousSMul F (Space G) := IsModuleTopology.toContinuousSMul F _
  have : ContinuousSMul (rationalPoints G) (Space G) := adjoint_continuous G
  have : CompactOpenExhaustion (Space G) := compactOpenExhaustion_of_finiteDimensional F _
  obtain ⟨hsep, hsc, hlc⟩ := CartanExponentialProof.lie_top (G := G)
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  have : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have ha' : ‖a‖ < 1 := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp ha0
  have ha'' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let e := (Module.finBasis F (Space G)).equivFun
  have he : Continuous e.toLinearMap := IsModuleTopology.continuous_of_linearMap _
  obtain ⟨p, d, hp, hep⟩ := coeff_polynomial e
  obtain ⟨M, hMc, hMo, -⟩ := CompactOpenExhaustion.exists_superset (∅ : Set (Space G)) isCompact_empty
  let E := tube (coeff (G := G)) M a
  have hE (n : ℕ) : IsClopen (E n) := clopen_tube _ hMo ha n
  have hb {B : Set (Space G)} (hB : IsCompact B) :
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ z ∈ B, z ∈ E n → ‖coeff z‖ ≤ C * ‖a‖ ^ n := by
    unfold E
    rw [hep]
    exact tube_bound p e.toLinearMap he hMc ha' hB
  refine ⟨E, M, hMo.mem_nhds M.zero_mem, hE, ?_, ?_, fun n z v hv => mem_tube_add _ M a n z v hv, ?_⟩
  · intro n z hz
    refine ⟨0, M.zero_mem, ?_⟩
    rw [smul_zero, add_zero]
    exact of_not_not fun h => hz (regular_of_coeff hG h)
  · filter_upwards [RegularGeneric.ae_coeff_adMinTrailingDegree_ne_zero dx] with z hz
    obtain ⟨C, -, hC⟩ := hb (isCompact_singleton (x := z))
    have ht : Tendsto (fun n : ℕ => C * ‖a‖ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha''.le ha').const_mul C
    have hpos : 0 < ‖coeff z‖ := norm_pos_iff.mpr hz
    filter_upwards [ht.eventually (gt_mem_nhds hpos)] with n hn
    exact fun hzn => hn.not_ge (hC n z rfl hzn)
  intro B hB K hK ho
  obtain ⟨C, hC, hsub⟩ := hb hB
  obtain ⟨D, hD, hgood, hdir⟩ := exists_directions hG dx
  obtain ⟨z₀, hz₀, -⟩ := hdir 1
  have hcont : Continuous (coeff (G := G)) := CartanCompact.continuous_coeff _
  obtain ⟨w, hw, hmin⟩ := hD.exists_isMinOn ⟨z₀, hz₀⟩ hcont.norm.continuousOn
  have hc : 0 < ‖coeff w‖ := norm_pos_iff.mpr (hgood w hw)
  obtain ⟨A, ρ, hA, hρ, hρ1, hfrac⟩ := fraction dx e hp ha'' ha' hc hC
  let I := closedBall (0 : F) 1
  let P := (fun q : F × Space G => q.1 • q.2) '' (I ×ˢ D)
  have hP : IsCompact P := ((isCompact_closedBall _ _).prod hD).image
    (continuous_fst.smul continuous_snd)
  obtain ⟨L, hLc, hLo, hL⟩ := CompactOpenExhaustion.exists_superset _ (hB.union hP)
  obtain ⟨H, hH, hvol⟩ := AdjointOverlap.volume hG dg dx hLc K hK ho
  refine ⟨A * H, ρ, mul_pos hA hH, hρ, hρ1, fun n g => ?_⟩
  obtain ⟨v, hv, hgv⟩ := hdir g
  let S := {z : Space G | z ∈ L ∧ g • z ∈ L}
  have hs : MeasurableSet S := (hLo.inter (hLo.preimage (continuous_const_smul g))).measurableSet
  have hsfin : dx S ≠ ∞ := measure_ne_top_of_subset (fun _ hx => hx.1) hLc.measure_ne_top
  have hv' : ‖coeff w‖ ≤ ‖MvPolynomial.eval (e v) p‖ := by
    have h : ‖coeff w‖ ≤ ‖coeff v‖ := hmin hv
    exact (congrFun hep v) ▸ h
  have hstab : ∀ t ∈ I, ∀ z : Space G, z + t • v ∈ S → z ∈ S := by
    intro t ht z hz
    have hmem : ∀ u ∈ D, t • u ∈ L := fun u hu => hL (.inr ⟨(t, u), ⟨ht, hu⟩, rfl⟩)
    have hgz : g • (z + t • v) = g • z + t • (g • v) := by
      change conjugation G g (z + t • v) = conjugation G g z + t • conjugation G g v
      rw [map_add, map_smul]
    have h := hz.2
    rw [hgz] at h
    exact ⟨by simpa only [add_sub_cancel_right] using L.sub_mem hz.1 (hmem v hv),
      by simpa only [add_sub_cancel_right] using L.sub_mem h (hmem _ hgv)⟩
  have hsmall : ∀ z ∈ B ∩ E n, ‖MvPolynomial.eval (e z) p‖ ≤ C * ‖a‖ ^ n := by
    intro z hz
    exact (congrFun hep z) ▸ hsub n z hz.1 hz.2
  have hf := hfrac n S (B ∩ E n) hs hsfin (hB.isClosed.measurableSet.inter
    (hE n).isOpen.measurableSet) hsmall v hv' hstab
  have hinc : {z | z ∈ B ∧ z ∈ E n ∧ g • z ∈ B} ⊆ (B ∩ E n) ∩ S :=
    fun _ hz => ⟨⟨hz.1, hz.2.1⟩, hL (.inl hz.1), hL (.inl hz.2.2)⟩
  have hdx' := (measureReal_mono hinc (measure_ne_top_of_subset Set.inter_subset_right hsfin)).trans hf
  calc
    _ ≤ dg.val.real (DoubleCoset.doubleCoset g K K) * (A * ρ ^ n * dx.real S) :=
      mul_le_mul_of_nonneg_left hdx' measureReal_nonneg
    _ = A * (dg.val.real (DoubleCoset.doubleCoset g K K) * dx.real S) * ρ ^ n := by ring
    _ ≤ A * H * ρ ^ n := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hvol g) hA.le) (pow_nonneg hρ.le _)

end Langlands.Endoscopy.LieKernel
