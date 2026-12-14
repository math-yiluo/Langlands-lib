import Langlands.Global.HermitianKernelBound
import Langlands.Global.SchwartzDyadicEnvelope

/-! # Passing the frame kernel identity to Schwartz bounds -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura
open scoped TensorProduct ComplexConjugate

namespace Langlands.Global.WeilSiegel

open scoped ENNReal
open Metric Set Filter _root_.Topology
open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic

variable {d : ℕ} {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : T2Space Af := Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology

variable (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
local notation "P" => adelicFramePairing σ a
local notation "F" => phaseFourier (frameHaar b) P
local notation "μ₀" => frameHaar b

variable {r : ℕ} (c : Basis (Fin r) ℚ (rationalLevels σ))

omit [Module.Finite ℚ B] in
private theorem box_mono {L N : Submodule ℤ B} (h : L ≤ N) : frameBox L ⊆ frameBox N := by
  let : IsTopologicalAddGroup Bf := IsModuleTopology.isTopologicalAddGroup Af Bf
  have hm : RationalLattice.completedIntegralLattice L ≤ RationalLattice.completedIntegralLattice N :=
    AddSubgroup.topologicalClosure_mono (AddSubgroup.map_mono (show L.toAddSubgroup ≤ N.toAddSubgroup from h))
  exact fun _ hx => ⟨hm hx.1, hm hx.2.1, hm hx.2.2⟩
private theorem box_finite_shift_dominated (L N : Submodule ℤ B) [Submodule.IsLattice ℚ L]
    [Submodule.IsLattice ℚ N] (φ : SchwartzMap X ℂ) (y : Xf) (hy : y ∈ frameBox N)
    (hc : Continuous (shiftedFrameTest (frameBoxTest L φ) (0, -y))) :
    IsFrameBoxDominated (shiftedFrameTest (frameBoxTest L φ) (0, -y)) := by
  refine ⟨hc.measurable, L ⊔ N, inferInstance, φ, fun z => ?_⟩
  by_cases h : -y + z.2 ∈ frameBox L
  · let U := frameDisplacements (RationalLattice.completedIntegralLattice (L ⊔ N))
    have he : z.2 ∈ frameBox (L ⊔ N) := by
      have ht := U.add_mem (box_mono (le_sup_right (a := L)) hy) (box_mono (le_sup_left (b := N)) h)
      rw [add_neg_cancel_left] at ht
      exact ht
    rw [shiftedFrameTest, frameBoxTest, indicator_of_mem
      (show (0, -y) + z ∈ Prod.snd ⁻¹' frameBox L from h), frameBoxTest,
      indicator_of_mem (show z ∈ Prod.snd ⁻¹' frameBox (L ⊔ N) from he)]
    simp
  · rw [shiftedFrameTest, frameBoxTest, indicator_of_notMem
      (show (0, -y) + z ∉ Prod.snd ⁻¹' frameBox L from h), norm_zero]
    exact norm_nonneg _

private theorem continuous_section {W : Type} [TopologicalSpace W] (p : W → W → Circle)
    (hp : Continuous fun z : W × W => p z.1 z.2) (x : W) : Continuous fun y => (p x y : ℂ) :=
  continuous_subtype_val.comp (hp.comp (continuous_const.prodMk continuous_id))

private theorem box_fourier_shift (f : Z → ℂ) (h : Continuous (F f)) (h' : IsFrameBoxDominated (F f))
    (x : Z) : Continuous (F (shiftedFrameTest f x)) ∧ IsFrameBoxDominated (F (shiftedFrameTest f x)) := by
  have he : F (shiftedFrameTest f x) = fun y => F f y * conj (P x y : ℂ) :=
    funext (fourier_shiftedFrameTest b σ a f x)
  rw [he]
  have hc := h.mul (Complex.continuous_conj.comp (continuous_section P (continuous_adelicFramePairing σ a) x))
  obtain ⟨_, L, hL, φ, hφ⟩ := h'
  exact ⟨hc, hc.measurable, L, hL, φ, fun z => by simpa using hφ z⟩

/-- The box tests on one lattice satisfy the continuity and Fourier bounds
needed for the phase comparison. -/
def IsFrameFourierBox (L : Submodule ℤ B) : Prop :=
  ∀ φ : SchwartzMap X ℂ, Continuous (frameBoxTest L φ) ∧
    Continuous (F (frameBoxTest L φ)) ∧ IsFrameBoxDominated (F (frameBoxTest L φ))

private theorem box_nonneg (L : Submodule ℤ B) (p : SchwartzMap X ℂ)
    (hp : ∀ x, 0 ≤ (p x).re) (z : Z) : 0 ≤ (frameBoxTest L p z).re := by
  unfold frameBoxTest
  rw [Set.indicator]
  split
  · exact hp _
  · simp

variable [IsSimpleRing B] {m : ℂ}

set_option maxHeartbeats 1000000 in
theorem IsFrameFourierBox.kernelBound (ha : IsUnit (a : B)) (hσ : σ.IsSecondKind)
    (hdiv : ∀ u : B, u ≠ 0 → IsUnit u) {L : Submodule ℤ B} [Submodule.IsLattice ℚ L]
    (ht : IsFrameFourierBox b σ a L) (N : Submodule ℤ B) [Submodule.IsLattice ℚ N]
    (p : SchwartzMap X ℂ) (hp : ∀ x, 0 ≤ (p x).re)
    {ι : Type*} {l : Filter ι} {k : ι → RowVector ℚ r → ℂ} (hk : IsLevelApproximation l k) :
    HasKernelBound μ₀ l (fun i => frameKernelWeight σ a c (k i))
      (fun z => (frameBoxTest N p z).re) := by
  let V := fun y : frameBox N => (fun z : Xf => -y.val + z) ⁻¹' frameBox L
  have hv (y : frameBox N) : IsOpen (V y) :=
    (frameBox_compact_open L).2.preimage (continuous_const.add continuous_id')
  have hc : frameBox N ⊆ ⋃ y : frameBox N, V y := by
    intro y hy
    have h0 := (RationalLattice.completedIntegralLattice L).zero_mem
    refine mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
    change -y + y ∈ frameBox L
    rw [neg_add_cancel]
    exact ⟨h0,h0,h0⟩
  obtain ⟨s, hs⟩ := (frameBox_compact_open N).1.elim_finite_subcover V hv hc
  let g := fun y : frameBox N => shiftedFrameTest (frameBoxTest L p) (0, -y.val)
  have hn (y : frameBox N) (z : Z) : 0 ≤ (g y z).re := box_nonneg L p hp _
  refine HasKernelBound.mono (HasKernelBound.sum s (fun y z => (g y z).re) ?_) ?_
  · intro y
    obtain ⟨htc, htF, htF'⟩ := ht p
    have hgc : Continuous (g y) := htc.comp (continuous_const.add continuous_id')
    obtain ⟨hc', hf'⟩ := box_fourier_shift b σ a _ htF htF' (0,-y.val)
    exact hasKernelBound_frameKernelWeight σ a c b ha hσ hdiv (g y) hgc
      (box_finite_shift_dominated L N p y.val y.property hgc) hc' hf' (hn y) hk
  · intro z
    by_cases hz : z ∈ Prod.snd ⁻¹' frameBox N
    · obtain ⟨y, hy, hvy⟩ := mem_iUnion₂.mp (hs hz)
      refine le_trans ?_ (Finset.single_le_sum (f := fun y => (g y z).re) (fun y _ => hn y z) hy)
      dsimp only [g]
      rw [frameBoxTest, indicator_of_mem hz, shiftedFrameTest, frameBoxTest,
        indicator_of_mem (show (0, -y.val) + z ∈ Prod.snd ⁻¹' frameBox L from hvy)]
      simp
    · dsimp only
      rw [frameBoxTest, indicator_of_notMem hz, Complex.zero_re]
      exact Finset.sum_nonneg fun y _ => hn y z

omit [IsSimpleRing B] in
private theorem box_tail (f : Z → ℂ) (N : Submodule ℤ B) [Submodule.IsLattice ℚ N]
    (φ : SchwartzMap X ℂ) (hf : ∀ z, ‖f z‖ ≤ ‖frameBoxTest N φ z‖)
    (p : SchwartzMap X ℂ) (hp : ∀ x, (1 + ‖x‖) * ‖φ x‖ ≤ (p x).re) :
    HasSmallTail f (fun z => (frameBoxTest N p z).re) := by
  intro ε hε
  refine ⟨closedBall (0 : X) ε⁻¹ ×ˢ frameBox N,
    (isCompact_closedBall _ _).prod (frameBox_compact_open N).1, fun z hz => ?_⟩
  refine (hf z).trans ?_
  by_cases h : z ∈ Prod.snd ⁻¹' frameBox N
  · dsimp only
    rw [frameBoxTest, indicator_of_mem h, frameBoxTest, indicator_of_mem h]
    have hlt : ε⁻¹ < ‖z.1‖ := by
      by_contra! hle
      exact hz ⟨by simpa using hle, h⟩
    change ‖φ z.1‖ ≤ ε * (p z.1).re
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hp z.1) hε.le)
    rw [← mul_assoc, mul_comm ε]
    exact le_mul_of_one_le_left (norm_nonneg _) ((inv_le_iff_one_le_mul₀ hε).mp
      (hlt.le.trans (le_add_of_nonneg_left zero_le_one)))
  · simp [frameBoxTest, h]

theorem IsFrameKernelLimit.integrable_of_box {ξ : Measure Z} (hl : IsFrameKernelLimit b σ a c ξ m)
    (ha : IsUnit (a : B)) (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    {L : Submodule ℤ B} [Submodule.IsLattice ℚ L] (ht : IsFrameFourierBox b σ a L)
    (f : Z → ℂ) (hf : IsFrameBoxDominated f) : Integrable f ξ := by
  obtain ⟨hm, N, hN, φ, hφ⟩ := hf
  have hg := hl.hasTemperateGrowth b σ a c ha hσ hdiv L ht N
  have hi : Integrable φ ((ξ.restrict (Prod.snd ⁻¹' frameBox N)).map Prod.fst) := φ.integrable
  have hj : Integrable (frameBoxTest N φ) ξ :=
    (integrable_indicator_iff (measurable_snd (frameBox_compact_open N).2.measurableSet)).mpr
      (hi.comp_aemeasurable measurable_fst.aemeasurable)
  exact hj.mono hm.aestronglyMeasurable (Eventually.of_forall hφ)

set_option maxHeartbeats 1400000 in
/-- The compact-test kernel limit suffices for the phase formula on continuous
tests with Schwartz bounds on both sides of Fourier transformation. -/
theorem IsFrameKernelLimit.integral_eq_phase_of_box {ξ : Measure Z} (hl : IsFrameKernelLimit b σ a c ξ m)
    (ha : IsUnit (a : B)) (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    {L : Submodule ℤ B} [Submodule.IsLattice ℚ L] (ht : IsFrameFourierBox b σ a L)
    (f : Z → ℂ) (hc : Continuous f) (hf : IsFrameBoxDominated f)
    (hc' : Continuous (F f)) (hf' : IsFrameBoxDominated (F f)) :
    (∫ x, f x ∂ξ) = m * phaseIntegralSeries μ₀ (adelicFramePhase σ a) f := by
  have hi := hl.integrable_of_box b σ a c ha hσ hdiv ht f hf
  have hj := (isFrameRowTest_of_box b f hc hf).2.1
  obtain ⟨k, hk, h⟩ := hl
  have hv := tendsto_frameKernelIntegral σ a c b ha hσ hdiv f hc hf hc' hf' hk
  obtain ⟨_, N, hN, φ, hφ⟩ := hf
  obtain ⟨ψ, hψ⟩ := exists_schwartz_envelope φ
  let p : SchwartzMap X ℂ := ψ.postcompCLM Complex.ofRealCLM
  have hp (x : X) : (1 + ‖x‖) * ‖φ x‖ ≤ (p x).re := hψ x
  have hn (x : X) : 0 ≤ (p x).re :=
    (mul_nonneg (by positivity) (norm_nonneg _)).trans (hp x)
  have hl' : IsFrameKernelLimit b σ a c ξ m := ⟨k, hk, h⟩
  have hg := hl'.hasTemperateGrowth b σ a c ha hσ hdiv L ht N
  have hpξ : Integrable p ((ξ.restrict (Prod.snd ⁻¹' frameBox N)).map Prod.fst) := p.integrable
  have hpi : Integrable (frameBoxTest N p) ξ :=
    (integrable_indicator_iff (measurable_snd (frameBox_compact_open N).2.measurableSet)).mpr
      (hpξ.comp_aemeasurable measurable_fst.aemeasurable)
  obtain ⟨W, hW, hdom, M, hM⟩ := ht.kernelBound b σ a c ha hσ hdiv N p hn hk
  let : (atBot : Filter (LevelNeighborhood r)).NeBot := levelNeighborhood_neBot r
  refine integral_eq_of_kernel_limit μ₀ ξ (fun i => frameKernelWeight σ a c (k i)) m ?_
    f hc hi (fun i => integrable_frameKernelWeight_mul σ a c b _ (hk.1 i).1 (hk.1 i).2.1 f hj)
    _ hv _ (box_nonneg N p hn) hpi.re (box_tail f N φ hφ p hp) W hW hdom hM
  intro u hu hus
  exact ⟨(h u hu hus).1, fun i => integrable_frameKernelWeight_mul σ a c b _ (hk.1 i).1
    (hk.1 i).2.1 u (hu.integrable_of_hasCompactSupport hus), (h u hu hus).2⟩

end Langlands.Global.WeilSiegel
