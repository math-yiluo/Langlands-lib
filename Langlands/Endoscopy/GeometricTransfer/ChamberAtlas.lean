import Langlands.Endoscopy.GeometricTransfer.ArchParameter
import Langlands.Endoscopy.GeometricTransfer.ChamberCutoff
import Langlands.Endoscopy.GeometricTransfer.ChamberWeights

/-! # A common invariant cutoff on a finite family of chambers -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer
universe u v w
variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem RayJet.weightedBump_one [FiniteDimensional ℝ F] (k : ι → ℕ) {c : ℝ}
    (hc : 0 < c) (t : ℝ) : ∀ᶠ y : ι → F in 𝓝 0, weightedBump k c t y = 1 := by
  have hs : Continuous (scale k t⁻¹ : (ι → F) → ι → F) :=
    continuous_pi fun i => continuous_const.smul (continuous_apply i)
  have ht : Tendsto (scale k t⁻¹ : (ι → F) → ι → F) (𝓝 0) (𝓝 0) := by
    have hz : scale k t⁻¹ (0 : ι → F) = 0 := by ext i; simp [scale]
    simpa only [hz] using hs.tendsto 0
  exact ht.eventually (shrinking_unitBump.one c hc)

namespace ArchOrbital.Chamber
open RayJet
variable {A : ArchOrbital.{u,v,w}} {D : Type} (charts : D → A.Chamber)
  {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] (P : E →L[ℂ] A.Q)
  (r : A.tests.Index → ι → F) (k : ι → ℕ)

/-- Homogeneous coordinates for the invariant parameter on regular regions,
and a stage containing orbital families supported sufficiently near zero. -/
structure Atlas where
  positive : ∀ i, 0 < k i
  region : ∀ d, Set (charts d).E
  isOpen : ∀ d, IsOpen (region d)
  index : ∀ d, (charts d).E → A.tests.Index
  agrees : ∀ x d, ∀ᶠ z in 𝓝[region d] 0,
    A.tests.eval (index d z) x = (charts d).extend x z
  q : ∀ d, (charts d).E → ι → F
  coordinates : ∀ d, Coordinates k (q d)
  parameter : ∀ d z, z ∈ region d → r (index d z) = q d z
  rays : ∀ d (v : (charts d).Ω), ∀ᶠ t in 𝓝[>] (0 : ℝ),
    r ((charts d).point v t) = q d (t • v.val)
  contains : ∃ R : ℝ, 0 < R ∧ ∀ x : A.Q,
    (∀ i, R < ‖r i‖ → A.tests.eval i x = 0) → ∃ y, P y = x
  control : ∀ U ∈ 𝓝 (0 : E), ∃ (N : ℕ) (ε : ℝ), 0 < ε ∧ ∀ y : E,
    (∀ d n, n ≤ N → ∀ z ∈ region d,
      ‖iteratedFDeriv ℝ n (fun a => A.tests.eval (index d a) (P y)) z‖ < ε) → y ∈ U

namespace Atlas
variable {charts P r k} {S : Set A.X} (B : Atlas charts P r k) (H : A.SmoothParameter S r)

include B H in
theorem ray_over (d : D) (v : (charts d).Ω) : ((charts d).ray v).Over S := by
  apply Ray.over_of_tendsto _ H.cut
  apply tendsto_comap_iff.mpr
  have hv : Tendsto (fun t : ℝ => t • v.val) (𝓝[>] 0) (𝓝 0) := by
    have ht : Continuous (fun t : ℝ => t • v.val) := continuous_id.smul continuous_const
    simpa using (ht.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hq := (B.coordinates d).smooth.continuous.tendsto 0
  rw [((B.coordinates d).zero 0).mpr rfl] at hq
  exact (hq.comp hv).congr' ((B.rays d v).mono fun _ he => he.symm)

variable [T1Space E]

theorem eq_zero (y : E) (hy : ∀ d z, z ∈ B.region d → A.tests.eval (B.index d z) (P y) = 0) :
    y = 0 := by
  by_contra hne
  obtain ⟨N, ε, hε, hc⟩ := B.control {y}ᶜ (compl_singleton_mem_nhds (Ne.symm hne))
  refine (hc y ?_) rfl
  intro d n _ z hz
  have he : (fun a => A.tests.eval (B.index d a) (P y)) =ᶠ[𝓝 z] (0 : (charts d).E → ℂ) := by
    filter_upwards [(B.isOpen d).mem_nhds hz] with a ha
    exact hy d a ha
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_zero]
  simpa using hε

variable [FiniteDimensional ℝ F]

omit [T1Space E] in
include H in
theorem lift (x : A.Q) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y : E,
      (∀ᶠ i in comap r (𝓝 0), A.tests.eval i (P y) = A.tests.eval i x) ∧
      ∀ d z, z ∈ B.region d → A.tests.eval (B.index d z) (P y) =
        weightedBump k c t (B.q d z) * A.tests.eval (B.index d z) x := by
  obtain ⟨R, hR, hstage⟩ := B.contains
  have htend : Tendsto (fun t : ℝ => t * c) (𝓝[>] 0) (𝓝 0) := by
    have ht : Continuous (fun t : ℝ => t * c) := continuous_id.mul continuous_const
    simpa using (ht.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin, htend.eventually (gt_mem_nhds hR),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t ht htR ht1
  obtain ⟨u, hu⟩ := H.multiply (weightedBump k c t) (weightedBump_smooth k hc t) x
  obtain ⟨y, hy⟩ := hstage u (by
    intro i hi
    rw [hu, weightedBump_off B.positive hc ht (le_of_lt ht1) _ (lt_trans htR hi), zero_mul])
  refine ⟨y, ?_, ?_⟩
  · filter_upwards [(tendsto_comap (f := r)).eventually (weightedBump_one k hc t)] with i hi
    rw [hy, hu, hi, one_mul]
  · intro d z hz
    rw [hy, hu, B.parameter d z hz]

variable [Finite D] [∀ d, FiniteDimensional ℝ (charts d).E]

include B H in
theorem patches : Nonempty (Patches charts P (comap r (𝓝 0))) := by
  have hshr : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ d,
      Shrinking (fun t => weightedBump k c t ∘ B.q d) id :=
    eventually_all.mpr fun d => (B.coordinates d).shrinking B.positive
  obtain ⟨c, hs, hc⟩ := (hshr.and self_mem_nhdsWithin).exists
  refine ⟨{ region := B.region, isOpen := B.isOpen, index := B.index, agrees := B.agrees,
            detects := ?_, χ := fun d t => weightedBump k c t ∘ B.q d, loss := fun _ => id,
            shrinking := hs, multiply := ?_, control := B.control }⟩
  · intro x y he
    have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ d, ∀ z ∈ B.region d, ‖z‖ ≤ t →
        A.tests.eval (B.index d z) (x - y) = 0 := by
      apply eventually_all.mpr
      intro d
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (he d))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with t ht z hz hzt
      rw [map_sub, sub_eq_zero]
      exact hsub (show z ∈ Metric.ball 0 δ by simpa using lt_of_le_of_lt hzt ht) hz
    obtain ⟨t, ⟨u, hu, hm⟩, hb', ht⟩ :=
      ((B.lift H (x - y) hc).and (hb.and self_mem_nhdsWithin)).exists
    have hz : u = 0 := by
      apply B.eq_zero u
      intro d z hz
      rw [hm d z hz]
      rcases le_or_gt ‖z‖ t with h | h
      · rw [hb' d z hz h, mul_zero]
      · exact mul_eq_zero_of_left ((hs d).off t ht z h) _
    filter_upwards [hu] with i hi
    rwa [hz, map_zero, map_zero, map_sub, eq_comm, sub_eq_zero] at hi
  · intro x
    filter_upwards [B.lift H x hc] with t ht
    obtain ⟨y, _, hy⟩ := ht
    exact ⟨y, hy⟩

include B H in
theorem stage : Stage charts P (comap r (𝓝 0)) := (B.patches H).some.stage

variable [IsUniformAddGroup E] [ContinuousSMul ℂ E] [FirstCountableTopology E] [CompleteSpace E]

/-- Closed Taylor coordinates from simultaneous multiplication in the orbital quotient. -/
def coefficients : A.Coefficients S := (B.stage H).coefficients H.cut (B.ray_over H)

theorem injective : Function.Injective (regular charts (B.ray_over H)) :=
  (B.patches H).some.injective H.cut (B.ray_over H)

end Atlas
end ArchOrbital.Chamber
end Langlands.Endoscopy.GeometricTransfer
