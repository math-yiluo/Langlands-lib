import Langlands.Global.HermitianLevelApproximation
import Langlands.Global.HermitianPhaseGrowth

/-! # Growth from a geometric limit of level kernels -/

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

section Cover

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [AddCommGroup Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [MeasurableSpace Y] [BorelSpace Y]

private theorem mass_le_of_integral {W : Type*} [MeasurableSpace W] (ξ : Measure W) (f : W → ℂ)
    (hf : Integrable f ξ) (h₀ : ∀ z, 0 ≤ (f z).re) {S : Set W} (hs : MeasurableSet S)
    (h : ∀ z ∈ S, 1 ≤ (f z).re) : ξ S ≤ ENNReal.ofReal ‖∫ z, f z ∂ξ‖ := by
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (Complex.re_le_norm _))
  rw [← RCLike.re_eq_complex_re, ← integral_re hf, ofReal_integral_eq_lintegral_ofReal hf.re
    (ae_of_all _ h₀), ← one_mul (ξ S), ← lintegral_indicator_const hs]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (h z hz)
  · simp [hz]

/-- Control of translates of a single test over one open finite box suffices
for all compact finite restrictions. -/
theorem temperateGrowth_of_box_translates (ξ : Measure (E × Y)) (f : E × Y → ℂ)
    (h₀ : ∀ z, 0 ≤ (f z).re) {U K : Set Y} (hu : IsOpen U) (hz : 0 ∈ U)
    (hk : IsCompact K)
    (hball : ∀ z : E × Y, ‖z.1‖ < 1 → z.2 ∈ U → 1 ≤ (f z).re)
    {M : ℝ} (hb : ∀ x : E, ∀ y ∈ K, Integrable (fun z => f ((-x, -y) + z)) ξ ∧
      ‖∫ z, f ((-x, -y) + z) ∂ξ‖ ≤ M) :
    ((ξ.restrict (Prod.snd ⁻¹' K)).map Prod.fst).HasTemperateGrowth := by
  let V := fun y : K => (fun z : Y => -y.val + z) ⁻¹' U
  have hv (y : K) : IsOpen (V y) := hu.preimage (continuous_const.add continuous_id')
  have hc : K ⊆ ⋃ y : K, V y := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, by simpa [V] using hz⟩
  obtain ⟨s, hs⟩ := hk.elim_finite_subcover V hv hc
  refine hasTemperateGrowth_of_unitBall _ (C := ∑ _y ∈ s, ENNReal.ofReal M) (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top) ?_
  intro x
  rw [Measure.map_apply measurable_fst measurableSet_ball,
    Measure.restrict_apply (measurable_fst measurableSet_ball)]
  have hsub : Prod.fst ⁻¹' ball x 1 ∩ Prod.snd ⁻¹' K ⊆ ⋃ y ∈ s, ball x 1 ×ˢ V y := by
    intro z h
    obtain ⟨y, hy, hvy⟩ := mem_iUnion₂.mp (hs h.2)
    exact mem_iUnion₂.mpr ⟨y, hy, h.1, hvy⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum fun y _ => ?_))
  obtain ⟨hi, hle⟩ := hb x y y.property
  refine (mass_le_of_integral ξ _ hi (fun _ => h₀ _) (measurableSet_ball.prod
    (hv y).measurableSet) ?_).trans (ENNReal.ofReal_le_ofReal hle)
  intro z h
  apply hball ((-x, -y.val) + z) _ h.2
  simpa [mem_ball, dist_eq_norm, sub_eq_neg_add] using h.1

end Cover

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

/-- A geometric limit on continuous compactly supported tests, with the
normalization factor kept separate from the measure. -/
def IsFrameKernelLimit (ξ : Measure Z) (m : ℂ) : Prop :=
  ∃ k : LevelNeighborhood r → RowVector ℚ r → ℂ, IsLevelApproximation atBot k ∧
    ∀ f : Z → ℂ, Continuous f → HasCompactSupport f → Integrable f ξ ∧
      Tendsto (fun i => m * frameKernelIntegral σ a c b f (k i)) atBot (𝓝 (∫ x, f x ∂ξ))

omit [Module.Finite ℚ B] in
private theorem box_mono {L N : Submodule ℤ B} (h : L ≤ N) : frameBox L ⊆ frameBox N := by
  let : IsTopologicalAddGroup Bf := IsModuleTopology.isTopologicalAddGroup Af Bf
  have hm : RationalLattice.completedIntegralLattice L ≤ RationalLattice.completedIntegralLattice N :=
    AddSubgroup.topologicalClosure_mono (AddSubgroup.map_mono (show L.toAddSubgroup ≤ N.toAddSubgroup from h))
  exact fun _ hx => ⟨hm hx.1, hm hx.2.1, hm hx.2.2⟩

private theorem box_shift_dominated (L N : Submodule ℤ B) [Submodule.IsLattice ℚ L]
    [Submodule.IsLattice ℚ N] (φ : SchwartzMap X ℂ) (hφ : HasCompactSupport φ)
    (x : X) (y : Xf) (hy : y ∈ frameBox N)
    (hc : Continuous (shiftedFrameTest (frameBoxTest L φ) (-x, -y))) :
    IsFrameBoxDominated (shiftedFrameTest (frameBoxTest L φ) (-x, -y)) := by
  let ψ : SchwartzMap X ℂ := (hφ.comp_homeomorph (Homeomorph.addLeft (-x))).toSchwartzMap
    (φ.smooth ⊤ |>.comp (contDiff_const.add contDiff_id))
  refine ⟨hc.measurable, L ⊔ N, inferInstance, ψ, fun z => ?_⟩
  by_cases h : -y + z.2 ∈ frameBox L
  · let U := frameDisplacements (RationalLattice.completedIntegralLattice (L ⊔ N))
    have he : z.2 ∈ frameBox (L ⊔ N) := by
      have ht := U.add_mem (box_mono (le_sup_right (a := L)) hy) (box_mono (le_sup_left (b := N)) h)
      rw [add_neg_cancel_left] at ht
      exact ht
    rw [shiftedFrameTest, frameBoxTest, indicator_of_mem
      (show (-x, -y) + z ∈ Prod.snd ⁻¹' frameBox L from h), frameBoxTest,
      indicator_of_mem (show z ∈ Prod.snd ⁻¹' frameBox (L ⊔ N) from he)]
    exact le_rfl
  · rw [shiftedFrameTest, frameBoxTest, indicator_of_notMem
      (show (-x, -y) + z ∉ Prod.snd ⁻¹' frameBox L from h), norm_zero]
    exact norm_nonneg _

private theorem exists_schwartz_majorant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ∃ φ : SchwartzMap E ℂ, HasCompactSupport φ ∧
      (∀ z, 0 ≤ (φ z).re) ∧ ∀ z, ‖z‖ < 1 → 1 ≤ (φ z).re := by
  obtain ⟨g, -, hg, hs, hn, h0⟩ :=
    exists_contDiff_tsupport_subset (E := E) (s := Set.univ) (x := 0) (n := ⊤) Filter.univ_mem
  obtain ⟨δ, hd, he⟩ := Metric.mem_nhds_iff.mp
    ((hs.continuous.continuousAt (x := 0)).preimage_mem_nhds
      (Ioi_mem_nhds (show (1 / 2 : ℝ) < g 0 by rw [h0]; norm_num)))
  let p := fun z : E => ((2 * g (δ • z) : ℝ) : ℂ)
  have hp : HasCompactSupport p := (hg.comp_homeomorph (Homeomorph.smulOfNeZero δ hd.ne')).comp_left
    (g := fun a => ((2 * a : ℝ) : ℂ)) (by simp)
  have hps : ContDiff ℝ (⊤ : ℕ∞) p :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hs.comp (contDiff_const.smul contDiff_id)))
  refine ⟨hp.toSchwartzMap hps, hp, fun z => ?_, fun z hz => ?_⟩
  · change 0 ≤ 2 * g (δ • z)
    exact mul_nonneg (by norm_num) (hn (Set.mem_range_self _)).1
  · change 1 ≤ 2 * g (δ • z)
    have hb : δ • z ∈ ball (0 : E) δ := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hd.le]
      exact mul_lt_of_lt_one_right hd hz
    have hl : 1 / 2 < g (δ • z) := he hb
    linarith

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

variable [IsSimpleRing B] {m : ℂ}

/-- The geometric kernel limit and the analytic one agree on compact tests. -/
theorem IsFrameKernelLimit.integral_eq_phase {ξ : Measure Z} (hl : IsFrameKernelLimit b σ a c ξ m)
    (ha : IsUnit (a : B)) (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (f : Z → ℂ) (hc : Continuous f) (hs : HasCompactSupport f) (hf : IsFrameBoxDominated f)
    (hc' : Continuous (F f)) (hf' : IsFrameBoxDominated (F f)) :
    Integrable f ξ ∧ (∫ x, f x ∂ξ) = m * phaseIntegralSeries μ₀ (adelicFramePhase σ a) f := by
  obtain ⟨k, hk, h⟩ := hl
  let : (atBot : Filter (LevelNeighborhood r)).NeBot := levelNeighborhood_neBot r
  exact ⟨(h f hc hs).1, tendsto_nhds_unique (h f hc hs).2
    ((tendsto_frameKernelIntegral σ a c b ha hσ hdiv f hc hf hc' hf' hk).const_mul m)⟩

/-- The projected measures for every finite lattice box have temperate growth.
Only one lattice is needed for the Fourier test hypothesis. -/
theorem IsFrameKernelLimit.hasTemperateGrowth {ξ : Measure Z} (hl : IsFrameKernelLimit b σ a c ξ m)
    (ha : IsUnit (a : B)) (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (L : Submodule ℤ B) [Submodule.IsLattice ℚ L]
    (ht : ∀ φ : SchwartzMap X ℂ, Continuous (frameBoxTest L φ) ∧
      Continuous (F (frameBoxTest L φ)) ∧ IsFrameBoxDominated (F (frameBoxTest L φ)))
    (N : Submodule ℤ B) [Submodule.IsLattice ℚ N] :
    ((ξ.restrict (Prod.snd ⁻¹' frameBox N)).map Prod.fst).HasTemperateGrowth := by
  obtain ⟨φ, hφ, hn, hb⟩ := exists_schwartz_majorant (E := X)
  let f := frameBoxTest L φ
  obtain ⟨hc, hF, hF'⟩ := ht φ
  have hf : IsFrameBoxDominated f := ⟨hc.measurable, L, inferInstance, φ, fun _ => le_rfl⟩
  have hfs : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (hφ.isCompact.prod (frameBox_compact_open L).1)
    intro z hz
    have h : z.2 ∈ frameBox L := by
      by_contra ht'
      exact hz (indicator_of_notMem (show z ∉ Prod.snd ⁻¹' frameBox L from ht') _)
    refine ⟨subset_tsupport _ ?_, h⟩
    rwa [Function.mem_support, show f z = φ z.1 from indicator_of_mem
      (show z ∈ Prod.snd ⁻¹' frameBox L from h) _] at hz
  obtain ⟨M, hM⟩ := exists_bound_shifted_phaseIntegralSeries b σ a ha hσ hdiv f hc hf hF hF'
  have h0 := (RationalLattice.completedIntegralLattice L).zero_mem
  refine temperateGrowth_of_box_translates ξ f ?_ (frameBox_compact_open L).2 ⟨h0,h0,h0⟩
    (frameBox_compact_open N).1 ?_ (M := ‖m‖ * M) ?_
  · intro z
    unfold f frameBoxTest
    rw [Set.indicator]
    split
    · exact hn _
    · simp
  · intro z hx hy
    rw [show f z = φ z.1 from indicator_of_mem (show z ∈ Prod.snd ⁻¹' frameBox L from hy) _]
    exact hb _ hx
  · intro x y hy
    let w : Z := (-x, -y)
    have hw : Continuous (shiftedFrameTest f w) := hc.comp (continuous_const.add continuous_id')
    obtain ⟨hwF, hwF'⟩ := box_fourier_shift b σ a f hF hF' w
    obtain ⟨hi, he⟩ := IsFrameKernelLimit.integral_eq_phase b σ a c hl ha hσ hdiv
      (shiftedFrameTest f w) hw (hfs.comp_homeomorph (Homeomorph.addLeft w))
      (box_shift_dominated L N φ hφ x y hy hw) hwF hwF'
    refine ⟨hi, ?_⟩
    change ‖∫ z, shiftedFrameTest f w z ∂ξ‖ ≤ _
    rw [he, norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)

end Langlands.Global.WeilSiegel
