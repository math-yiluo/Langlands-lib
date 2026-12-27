import Langlands.Endoscopy.GeometricTransfer.ChamberAtlas
import Langlands.Endoscopy.GeometricTransfer.JetClosedRange

/-! # Realizing chamber jets in subspaces preserved by parameter multipliers -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchOrbital
open RayJet
universe u v w
variable {A : ArchOrbital.{u,v,w}} {S : Set A.X}
  {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {r : A.tests.Index → ι → F} {k : ι → ℕ}
  {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  {P : E →L[ℂ] A.Q} {C : Submodule ℂ A.Q}

/-- Stability under smooth multiplication on orbital evaluations, together with
closedness in the chosen space of representatives. -/
structure MultiplierSubspace (C : Submodule ℂ A.Q) (P : E →L[ℂ] A.Q)
    (r : A.tests.Index → ι → F) : Prop where
  closed : IsClosed {x : E | P x ∈ C}
  stable : ∀ m : (ι → F) → ℂ, ContDiff ℝ ∞ m → ∀ x ∈ C, ∀ y : A.Q,
    (∀ i, A.tests.eval i y = m (r i) * A.tests.eval i x) → y ∈ C

/-- In particular, the tests vanishing on a specified family of regular indices. -/
theorem MultiplierSubspace.of_rows (J : Set A.tests.Index)
    (rows : ∀ x, x ∈ C ↔ ∀ i ∈ J, A.tests.eval i x = 0)
    (cont : ∀ i ∈ J, Continuous (A.tests.eval i ∘ P)) : MultiplierSubspace C P r where
  closed := by
    simp_rw [rows, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun hi =>
      isClosed_eq (cont i hi) continuous_const
  stable m _ x hx y hy := (rows y).mpr fun i hi => by rw [hy, (rows x).mp hx i hi, mul_zero]

namespace Chamber.Atlas
variable {D : Type} {charts : D → A.Chamber} (B : Atlas charts P r k)
  (H : A.SmoothParameter S r) (M : MultiplierSubspace C P r) [FiniteDimensional ℝ F]

include B H M in
theorem liftWithin {x : A.Q} (hx : x ∈ C) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y : C.comap P.toLinearMap,
      A.localize S (P y) = A.localize S x ∧ ∀ d z, z ∈ B.region d →
      A.tests.eval (B.index d z) (P y) = weightedBump k c t (B.q d z) *
        A.tests.eval (B.index d z) x := by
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
  have hm : P y ∈ C := hy.symm ▸ M.stable _ (weightedBump_smooth k hc t) x hx u hu
  refine ⟨⟨y, hm⟩, H.cut.localize_eq ?_, ?_⟩
  · filter_upwards [(tendsto_comap (f := r)).eventually (weightedBump_one k hc t)] with i hi
    rw [hy, hu, hi, one_mul]
  · intro d z hz
    change A.tests.eval _ (P y) = _
    rw [hy, hu, B.parameter d z hz]

variable [Finite D] [∀ d, FiniteDimensional ℝ (charts d).E]

/-- Restrict the sample map to the part of the stage lying over the subspace. -/
def subspaceSamples (C : Submodule ℂ A.Q) : C.comap P.toLinearMap →L[ℂ] (SampleIndex charts → ℂ) :=
  (sampled charts (B.ray_over H)).comp ((A.localize S).comp (P.domRestrict (C.comap P.toLinearMap)))

include M in
theorem smallWithin : JetLifts.SmallRepresentatives (B.subspaceSamples H C) := by
  intro U hU
  rw [nhds_subtype, mem_comap] at hU
  obtain ⟨V, hV, hv⟩ := hU
  obtain ⟨N, ε, hε, htest⟩ := B.control V hV
  refine ⟨through charts N, fun x hx => ?_⟩
  have hflat := through_detect charts (B.ray_over H) N (P x) hx
  have hshr : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ d,
      Shrinking (fun t => weightedBump k c t ∘ B.q d) id :=
    eventually_all.mpr fun d => (B.coordinates d).shrinking B.positive
  obtain ⟨c, hs, hc⟩ := (hshr.and self_mem_nhdsWithin).exists
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ d n, n ≤ N → ∀ z : (charts d).E,
      ‖iteratedFDeriv ℝ n (fun a => weightedBump k c t (B.q d a) *
        (charts d).extend (P x) a) z‖ < ε := by
    apply eventually_all.mpr
    intro d
    simp only [← Finset.mem_Iic, eventually_all_finset]
    intro n hn
    exact (hs d).small ((charts d).smooth (P x)) (hflat d)
      (by simpa [cutoffOrder_id] using hn) ε hε
  have hball : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ d, ∀ z ∈ B.region d, ‖z‖ ≤ t →
      A.tests.eval (B.index d z) (P x) = (charts d).extend (P x) z := by
    apply eventually_all.mpr
    intro d
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (B.agrees (P x) d))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with t ht z hz hzt
    exact hsub (show z ∈ Metric.ball 0 δ by simpa using lt_of_le_of_lt hzt ht) hz
  obtain ⟨t, ⟨y, hy, he⟩, ht, hb, ht0⟩ := ((B.liftWithin H M (x := P x) x.property hc).and
    (hsmall.and (hball.and self_mem_nhdsWithin))).exists
  refine ⟨y, hv (htest y ?_), congrArg (sampled charts (B.ray_over H)) hy⟩
  intro d n hn z hz
  have hagree : (fun a => A.tests.eval (B.index d a) (P y)) =ᶠ[𝓝 z]
      (fun a => weightedBump k c t (B.q d a) * (charts d).extend (P x) a) := by
    filter_upwards [(B.isOpen d).mem_nhds hz] with a ha
    rw [he d a ha]
    rcases le_or_gt ‖a‖ t with h | h
    · rw [hb d a ha h]
    · have hoff : weightedBump k c t (B.q d a) = 0 := (hs d).off t ht0 a h
      rw [hoff, zero_mul, zero_mul]
  rw [(hagree.iteratedFDeriv ℝ n).eq_of_nhds]
  exact ht d n hn z

variable [T1Space E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
  [FirstCountableTopology E] [CompleteSpace E]

include B H M in
theorem realizeWithin (x : A.Q) (matchOrders : ∀ n : ℕ, ∃ y ∈ C, ∀ d m, m ≤ n →
    homogeneous ((charts d).extend y) m = homogeneous ((charts d).extend x) m) :
    ∃ y ∈ C, A.localize S y = A.localize S x := by
  let : IsUniformAddGroup (C.comap P.toLinearMap) :=
    IsUniformAddGroup.comap (C.comap P.toLinearMap).subtype
  let : FirstCountableTopology (C.comap P.toLinearMap) :=
    (IsInducing.subtypeVal (t := (C.comap P.toLinearMap : Set E))).firstCountableTopology
  let : CompleteSpace (C.comap P.toLinearMap) := M.closed.isComplete.completeSpace_coe
  have he : ∃ y, B.subspaceSamples H C y = sampled charts (B.ray_over H) (A.localize S x) := by
    apply (B.smallWithin H M).realize_orders (fun j => j.1)
    intro n
    obtain ⟨y, hy, hmatch⟩ := matchOrders n
    obtain ⟨_, u, hu, _⟩ := (B.liftWithin H M hy zero_lt_one).exists
    refine ⟨u, fun j hj => ?_⟩
    change sampled charts (B.ray_over H) (A.localize S (P u)) j = _
    rw [hu]
    rcases j with ⟨m, d, v⟩
    exact ((charts d).read_ray y v.val m).trans
      ((congrFun (hmatch d m hj) v.val.val).trans ((charts d).read_ray x v.val m).symm)
  obtain ⟨y, hy⟩ := he
  exact ⟨P y, y.property, (B.coefficients H).closed.injective hy⟩

end Chamber.Atlas
end Langlands.Endoscopy.GeometricTransfer.ArchOrbital
