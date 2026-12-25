import Langlands.Stabilization.Local.WeightedReal.OrbitalDensity
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Continuity of integration against an orbital density -/

noncomputable section

open Langlands.Analysis MeasureTheory Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Local.WeightedReal

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- A smooth compact cutoff equal to one near a compact set of heights. -/
theorem exists_orbitalCutoff {K : Set X} (hK : IsCompact K) :
    ∃ b : ManifoldTestFunction 𝓘(ℝ, E) X, ∀ᶠ y in 𝓝ˢ K, b.val y = 1 := by
  let := ChartedSpace.locallyCompactSpace E X
  obtain ⟨T, hT, hKT, _⟩ := exists_compact_between hK isOpen_univ (subset_univ K)
  obtain ⟨f, h1, h0, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, E) (n := ⊤) hK.isClosed hKT
  have ht : HasCompactSupport (fun x => (f x : ℂ)) := by
    apply HasCompactSupport.of_support_subset_isCompact hT
    intro x hx
    by_contra h
    exact hx (by simp [h0 x h])
  refine ⟨⟨_, Complex.ofRealCLM.contDiff.contMDiff.comp f.contMDiff, ht⟩, ?_⟩
  filter_upwards [h1] with x hx
  change (f x : ℂ) = 1
  simp [hx]

omit [FiniteDimensional ℝ E] [SecondCountableTopology X] in
open ManifoldTestFunction in
/-- The chart estimates give continuity for the locally convex test topology. -/
theorem continuous_of_orbital_distribution
    {J : ManifoldTestFunction 𝓘(ℝ, E) X →ₗ[ℂ] ℂ} (hJ : IsDistribution J) :
    letI := testTopology E X
    Continuous J := by
  let := testTopology E X
  rw [continuous_iff_le_induced]
  apply sInf_le
  refine ⟨?_, isTopologicalAddGroup_induced (J.restrictScalars ℝ),
    continuousSMul_induced (J.restrictScalars ℝ), LocallyConvexSpace.induced (J.restrictScalars ℝ)⟩
  intro x
  rw [continuous_induced_rng]
  exact (hJ.chartCLM 𝓘(ℝ, E) x).continuous

omit [FiniteDimensional ℝ E] [SecondCountableTopology X] in
open ManifoldTestFunction in
/-- An order zero estimate on compact supports suffices for test continuity. -/
theorem continuous_of_orbital_bound (J : ManifoldTestFunction 𝓘(ℝ, E) X →ₗ[ℂ] ℂ)
    (h : ∀ K : Set X, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : ManifoldTestFunction 𝓘(ℝ, E) X, tsupport f.val ⊆ K →
        ∀ B : ℝ, (∀ y ∈ K, ‖f.val y‖ ≤ B) → ‖J f‖ ≤ C * B) :
    letI := testTopology E X
    Continuous J := by
  apply continuous_of_orbital_distribution E
  intro x L hL hsub
  have hc := (continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) x).mono hsub
  obtain ⟨C, hC, hbound⟩ := h _ (hL.image_of_continuousOn hc)
  refine ⟨0, C, hC, fun f hf => hbound f hf _ ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, chartDerivativeSup,
    norm_iteratedFDerivWithin_zero]
  exact le_csSup (hL.image_of_continuousOn
    (f.property.1.continuous.comp_continuousOn hc).norm).bddAbove ⟨y, hy, rfl⟩

variable [MeasurableSpace X] [BorelSpace X] {Q : Type*} [MeasurableSpace Q]
  {μ : Measure Q} {p : Q → X} {w : Q → ℂ}

omit [FiniteDimensional ℝ E] [SecondCountableTopology X] [IsManifold 𝓘(ℝ, E) ∞ X] in
private theorem integrable_density (hp : Measurable p)
    (hw : ∀ K : Set X, IsCompact K → IntegrableOn w (p ⁻¹' K) μ)
    (f : ManifoldTestFunction 𝓘(ℝ, E) X) :
    Integrable (fun q => w q * f.val (p q)) μ := by
  have hK := f.property.2.isCompact
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn f.property.1.continuous.continuousOn
  have hs : Function.support (fun q => w q * f.val (p q)) ⊆ p ⁻¹' tsupport f.val := by
    intro q hq
    apply subset_tsupport f.val
    exact right_ne_zero_of_mul hq
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  exact (hw _ hK).integrable.mul_bdd
    (f.property.1.continuous.measurable.comp hp).aestronglyMeasurable
    ((ae_restrict_mem (hp hK.measurableSet)).mono fun q hq => hB _ hq)

omit [FiniteDimensional ℝ E] [SecondCountableTopology X] [IsManifold 𝓘(ℝ, E) ∞ X] in
private theorem density_bound (hp : Measurable p) (K : Set X) (hK : IsCompact K)
    (hw : IntegrableOn w (p ⁻¹' K) μ) (f : ManifoldTestFunction 𝓘(ℝ, E) X)
    (hf : tsupport f.val ⊆ K) (B : ℝ) (hB : ∀ x ∈ K, ‖f.val x‖ ≤ B) :
    ‖∫ q, w q * f.val (p q) ∂μ‖ ≤ (∫ q in p ⁻¹' K, ‖w q‖ ∂μ) * B := by
  have hz : ∀ q ∉ p ⁻¹' K, w q * f.val (p q) = 0 := by
    intro q hq
    rw [image_eq_zero_of_notMem_tsupport (fun h => hq (hf h)), mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hw.integrable.norm.mul_const B)
  filter_upwards [ae_restrict_mem (hp hK.measurableSet)] with q hq
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB _ hq) (norm_nonneg _)

/-- Absolute convergence, compact estimate and extension for an orbital density. -/
theorem orbitalDensity (X : Type*) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [MeasurableSpace X] [BorelSpace X]
    (Q : Type*) [MeasurableSpace Q] (μ : Measure Q) (p : Q → X) (w : Q → ℂ) :
    OrbitalDensityStatement E X Q μ p w := by
  let := testTopology E X
  intro hp hw
  have hi := integrable_density E hp hw
  let J : ManifoldTestFunction 𝓘(ℝ, E) X →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ q, w q * f.val (p q) ∂μ
      map_add' := by
        intro f g
        simp only [Submodule.coe_add, Pi.add_apply, mul_add, integral_add (hi f) (hi g)]
      map_smul' := by
        intro c f
        simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, mul_smul_comm,
          integral_smul, RingHom.id_apply] }
  have hJ : Continuous J := by
    apply continuous_of_orbital_bound E
    intro K hK
    exact ⟨_, integral_nonneg (fun _ => norm_nonneg _), density_bound E hp K hK (hw K hK)⟩
  refine ⟨J, hJ, fun f => ⟨hi f, rfl⟩, fun K hK => density_bound E hp K hK (hw K hK), ?_⟩
  intro V _ _ _ A _ _ _ _ _ H hH a ha
  let := almostCompactTopology E V H
  obtain ⟨b, hb⟩ := exists_orbitalCutoff V (isCompact_singleton (x := a))
  rw [nhdsSet_singleton] at hb
  let T : almostCompact E V H →ₗ[ℂ] ManifoldTestFunction 𝓘(ℝ, E) X :=
    (LinearMap.proj b).comp (cutoffFamily E V H)
  have hT : Continuous T := (continuous_apply b).comp
    (show Continuous (cutoffFamily E V H) from continuous_induced_dom)
  let L := J.comp T
  have hcut (f : almostCompact E V H) :
      (fun q => w q * (T f).val (p q)) =ᵐ[μ] (fun q => w q * f.val (p q)) := by
    filter_upwards [ha] with q hq
    change w q * (b.val (H (p q)) * f.val (p q)) = _
    rw [hq, hb.self_of_nhds, one_mul]
  have hL (f : almostCompact E V H) : L f = ∫ q, w q * f.val (p q) ∂μ :=
    integral_congr_ae (hcut f)
  refine ⟨⟨b, hb⟩, L, hJ.comp hT, ?_, fun f => ⟨(hi _).congr (hcut f), hL f⟩, ?_⟩
  · exact LinearMap.ext fun f => hL (includeCompactTest E V hH f)
  intro c f
  rw [hL, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ha] with q hq
  change w q * (c.val (H (p q)) * f.val (p q)) = _
  rw [hq, mul_left_comm]

end Langlands.Stabilization.Local.WeightedReal
