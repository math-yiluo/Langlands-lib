import Langlands.Global.HermitianExtendedSum
import Langlands.Global.HermitianSmoothTest

/-! # Separated tests on an extended Hermitian space -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

open _root_.Topology Filter Set
open scoped ContDiff

section Block
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]

/-- Ambient smooth factors for the free, unit, skew and level coordinates.
The unit factor is supported inside the open set of units. -/
structure BlockChartTest (E A : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing A] [NormedAlgebra ℝ A] where
  free : E → ℂ
  unit : A → ℂ
  skew : A → ℂ
  level : A → ℂ
  free_smooth : ContDiff ℝ ∞ free
  unit_smooth : ContDiff ℝ ∞ unit
  skew_smooth : ContDiff ℝ ∞ skew
  level_smooth : ContDiff ℝ ∞ level
  free_compact : HasCompactSupport free
  unit_compact : HasCompactSupport unit
  skew_compact : HasCompactSupport skew
  level_compact : HasCompactSupport level
  unit_range : tsupport unit ⊆ range (Units.val : Aˣ → A)
  level_zero : level 0 = 1

namespace BlockChartTest

variable (T : BlockChartTest E A)

/-- The factor on the free chart coordinates. -/
def separated (x : E) (y : Aˣ) (w : A) : ℂ := T.free x * (T.skew w * T.unit y)

section Normalize

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]

/-- The separated factor can be chosen to have iterated integral one for any
skew subspace and Haar measures. -/
theorem exists_normalized (W : Submodule ℝ A) (dx : Measure E) (dw : Measure W) (dy : Measure Aˣ)
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure] :
    ∃ T : BlockChartTest E A, (∫ x, ∫ w, ∫ y, T.separated x y w ∂dy ∂dw ∂dx) = 1 := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  obtain ⟨f, hf, hfc, _, hfi⟩ := exists_normalized_bump_along dx id continuous_id 0
    univ_mem (fun _ h _ => h)
  obtain ⟨g, hg, hgc, _, hgi⟩ := exists_normalized_bump_along dw (Subtype.val : W → A)
    continuous_subtype_val 0 univ_mem (fun _ h _ =>
      W.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage h)
  have hy : IsOpenEmbedding (Units.val : Aˣ → A) := Units.isOpenEmbedding_val
  obtain ⟨k, hk, hkc, hkr, hki⟩ := exists_normalized_bump_along dy Units.val hy.continuous 1
    (hy.isOpen_range.mem_nhds (mem_range_self _)) (fun _ h hs => hy.isInducing.isCompact_preimage' h hs)
  obtain ⟨b, _, hbc, hbd, _, hb⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (show (univ : Set A) ∈ 𝓝 0 from univ_mem)
  have hc : HasCompactSupport (fun x => (b x : ℂ)) := by
    refine IsCompact.of_isClosed_subset hbc isClosed_closure (closure_mono ?_)
    exact fun x hx h => hx (by simp [show b x = 0 from h])
  refine ⟨⟨f, k, g, fun x => b x, hf, hk, hg, Complex.ofRealCLM.contDiff.comp hbd,
    hfc, hkc, hgc, hc, hkr, by simp [hb]⟩, ?_⟩
  simp only [separated, integral_const_mul, hki, mul_one, hgi]
  exact hfi

end Normalize

variable (σ : AlgebraInvolution ℝ A) (q : E → A)

/-- The extension to the ambient space by the ambient unit bump, which vanishes
when the middle coordinate is singular. -/
def onSpace (p : E × A × A) : ℂ :=
  T.level (σ.hyperbolicValue q p.1 p.2.1 p.2.2) *
    (T.free p.1 * (T.skew (σ.hyperbolicSkew p.2.1 p.2.2) * T.unit p.2.1))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] in
theorem onSpace_unit (x : E) (y : Aˣ) (z : A) :
    T.onSpace σ q (x, y, z) = T.level (σ.hyperbolicValue q x y z) *
      T.separated x y (σ.hyperbolicSkew y z) := rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] in
theorem onSpace_singular (x : E) (y z : A) (hy : ¬ IsUnit y) :
    T.onSpace σ q (x, y, z) = 0 := by
  have h : T.unit y = 0 := by
    by_contra hn
    exact hy (T.unit_range (subset_tsupport _ hn))
  simp [onSpace, h]

omit [FiniteDimensional ℝ E] in
theorem smooth_onSpace (hq : ContDiff ℝ ∞ q) : ContDiff ℝ ∞ (T.onSpace σ q) := by
  have hi : ContDiff ℝ ∞ σ := σ.linear.toContinuousLinearMap.contDiff
  unfold onSpace AlgebraInvolution.hyperbolicValue AlgebraInvolution.hyperbolicSkew
  refine (T.level_smooth.comp ?_).mul ((T.free_smooth.comp contDiff_fst).mul
    ((T.skew_smooth.comp ?_).mul (T.unit_smooth.comp (contDiff_fst.comp contDiff_snd))))
  all_goals fun_prop

omit [FiniteDimensional ℝ E] in
/-- The full support is compact because one recovers the last coordinate
continuously from the four bounded chart coordinates on the unit patch. -/
theorem compact_onSpace (hq : Continuous q) : HasCompactSupport (T.onSpace σ q) := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  have hy : IsOpenEmbedding (Units.val : Aˣ → A) := Units.isOpenEmbedding_val
  have hu := hy.isInducing.isCompact_preimage' T.unit_compact T.unit_range
  let K := tsupport T.free ×ˢ (Units.val ⁻¹' tsupport T.unit) ×ˢ
    tsupport T.level ×ˢ tsupport T.skew
  have hK : IsCompact K := IsCompact.prod T.free_compact
    (hu.prod (IsCompact.prod T.level_compact T.skew_compact))
  let Φ : E × Aˣ × A × A → E × A × A := fun p =>
    (p.1, p.2.1, σ.hyperbolicLast q p.2.2.1 p.1 p.2.1 p.2.2.2)
  have hi := σ.linear.continuous_of_finiteDimensional
  have hΦ : Continuous Φ := by
    have hinv : Continuous (fun y : Aˣ => (↑(σ.units y)⁻¹ : A)) := by
      simp only [← σ.units_inv, AlgebraInvolution.units_val]
      exact hi.comp (hy.continuous.comp continuous_inv)
    unfold Φ AlgebraInvolution.hyperbolicLast
    exact continuous_fst.prodMk ((hy.continuous.comp continuous_snd.fst).prodMk
      ((hinv.comp continuous_snd.fst).mul (by fun_prop)))
  have hs : Function.support (T.onSpace σ q) ⊆ Φ '' K := by
    rintro ⟨x, y, z⟩ h
    simp only [Function.mem_support, onSpace, ne_eq, mul_eq_zero, not_or] at h
    have hu' := subset_tsupport T.unit h.2.2.2
    obtain ⟨u, rfl⟩ := T.unit_range hu'
    refine ⟨(x, u, σ.hyperbolicValue q x u z, σ.hyperbolicSkew u z),
      ⟨subset_tsupport _ h.2.1, hu', subset_tsupport _ h.1, subset_tsupport _ h.2.2.1⟩, ?_⟩
    simp only [Φ, AlgebraInvolution.hyperbolicLast_value_skew]
  exact (hK.image hΦ).of_isClosed_subset isClosed_closure (closure_minimal hs (hK.image hΦ).isClosed)

/-- The corresponding real Schwartz function on the extended space. -/
def schwartz (hq : ContDiff ℝ ∞ q) : SchwartzMap (E × A × A) ℂ :=
  (T.compact_onSpace σ q hq.continuous).toSchwartzMap (T.smooth_onSpace σ q hq)

end BlockChartTest

end Block

variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
local notation "A" => ℝ ⊗[ℚ] D
local notation "Af" => FiniteAdeles ℚ
local notation "F" => Af ⊗[ℚ] D
local notation "Z" => adelicPlaneSpace ι D
open Set
open scoped Classical Pointwise
local notation "X" => planeSpaceOver ι D ℝ
local notation "Xf" => planeSpaceOver ι D Af
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : T2Space F := (planeCoefficientCoordinates (D := D) Af).symm.t2Space
private local instance : SecondCountableTopology F :=
  (planeCoefficientCoordinates (D := D) Af).secondCountableTopology
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : LocallyCompactSpace F :=
  (planeCoefficientCoordinates (D := D) Af).isClosedEmbedding.locallyCompactSpace
open Langlands.Automorphic.CuspidalWhittaker
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
local notation "E" => (ι → A)
variable (θ : AlgebraInvolution ℚ D) (c : ι → D)
local notation "σ" => θ.baseChange ℝ
local notation "p₀" => (planeBlockIndex θ ι + 2 * finrank ℝ θ.realSkew)

theorem realPlaneBlock_smooth : ContDiff ℝ ∞ (realPlaneBlock θ c) := by
  have hi : ContDiff ℝ ∞ (σ) := (σ).linear.toContinuousLinearMap.contDiff
  unfold realPlaneBlock diagonalPair
  fun_prop

theorem planeValueOver_real_smooth : ContDiff ℝ ∞ (planeValueOver θ c ℝ) := by
  have hi : ContDiff ℝ ∞ (σ) := (σ).linear.toContinuousLinearMap.contDiff
  have hq := realPlaneBlock_smooth θ c
  change ContDiff ℝ ∞ (fun x : X => realPlaneBlock θ c x.1 +
    ((σ) x.2.1 * x.2.2 + (σ) x.2.2 * x.2.1))
  fun_prop

/-- Normalized real dilation followed by multiplication by a character of the value. -/
def realPlaneAction (t : ℝˣ) (u : Dual ℝ A) (φ : X → ℂ) (p : X) : ℂ :=
  ((t : ℝ) ^ p₀ • φ ((t : ℝ) • p)) *
    (realModulation (planeValueOver θ c ℝ p) u : ℂ)

theorem realPlaneAction_continuous (t : ℝˣ) (u : Dual ℝ A) {φ : X → ℂ} (h : Continuous φ) :
    Continuous (realPlaneAction θ c t u φ) := by
  have hφ : Continuous (fun p : X => φ ((t : ℝ) • p)) := h.comp (continuous_id.const_smul (t : ℝ))
  refine (hφ.const_smul ((t : ℝ) ^ p₀)).mul ?_
  exact continuous_subtype_val.comp (Real.continuous_probChar.comp
    (u.continuous_of_finiteDimensional.comp (planeValueOver_real_smooth θ c).continuous))

theorem realPlaneAction_compact (t : ℝˣ) (u : Dual ℝ A) {φ : X → ℂ} (h : HasCompactSupport φ) :
    HasCompactSupport (realPlaneAction θ c t u φ) := by
  refine IsCompact.of_isClosed_subset (h.comp_smul t.ne_zero) isClosed_closure (closure_mono ?_)
  intro x hx hzero
  exact hx (by simp [realPlaneAction, show φ ((t : ℝ) • x) = 0 from hzero])

variable (dx : Measure (ι → ℝ ⊗[ℚ] D)) (dw : Measure θ.realSkew) (dy : Measure (ℝ ⊗[ℚ] D)ˣ)

/-- Evaluate a test on the real unit chart of a rational level. -/
def realPlaneIntegral (i : rationalLevels θ) (φ : X → ℂ) : ℂ :=
  (θ.baseChange ℝ).hyperbolicChartIntegral (realPlaneBlock θ c) θ.realSkew.subtype dx dw dy
    (realLevel θ i) (fun x y z => φ (x, y, z))

/-- On a rational fiber the character in the real action factors out of all three integrals. -/
theorem realPlaneIntegral_action (hc : ∀ i, θ (c i) = c i) (i : rationalLevels θ) (t : ℝˣ) (u : Dual ℝ A) (φ : X → ℂ) :
    realPlaneIntegral θ c dx dw dy i (realPlaneAction θ c t u φ) =
      realPlaneIntegral θ c dx dw dy i (fun p => (t : ℝ) ^ p₀ •
        φ ((t : ℝ) • p)) * (realModulation (realLevel θ i) u : ℂ) := by
  have he (x : E) (w : θ.realSkew) (y : Aˣ) : planeValueOver θ c ℝ
      (x, y, (θ.baseChange ℝ).hyperbolicLast (realPlaneBlock θ c) (realLevel θ i) x y w) =
      realLevel θ i :=
    ((θ.baseChange ℝ).hyperbolicValue_skew_last (realPlaneBlock θ c) (realLevel θ i)
      (realLevel_symmetric θ i) x (realPlaneBlock_symmetric θ c hc x) y w w.property).1
  simp only [realPlaneIntegral, AlgebraInvolution.hyperbolicChartIntegral, realPlaneAction,
    Submodule.subtype_apply, he, integral_mul_const]

private theorem plane_action_singular (T : BlockChartTest E A) (t : ℝˣ) (u : Dual ℝ A)
    (p : X) (hp : ¬ IsUnit p.2.1) :
    realPlaneAction θ c t u (T.onSpace (θ.baseChange ℝ) (realPlaneBlock θ c)) p = 0 := by
  have hy : ¬ IsUnit ((t : ℝ) • p.2.1) := by
    rintro ⟨y, hy⟩
    apply hp
    refine ⟨t⁻¹ • y, ?_⟩
    rw [Units.val_smul, hy]
    exact inv_smul_smul t p.2.1
  unfold realPlaneAction
  rw [show (t : ℝ) • p = ((t : ℝ) • p.1, (t : ℝ) • p.2.1, (t : ℝ) • p.2.2) from rfl,
    T.onSpace_singular _ _ _ _ _ hy, smul_zero, zero_mul]

variable (K : Set (planeSpaceOver ι D (FiniteAdeles ℚ)))
    (ν : rationalLevels θ → Measure (planeSpaceOver ι D (FiniteAdeles ℚ)))
    (m : rationalLevels θ → ℝ) (a : ℝ)

/-- Expand a modulated dilation of the block test along rational levels. -/
theorem planeChartSum_eq_action_series (hc : ∀ i, θ (c i) = c i)
    (T : BlockChartTest E A) (t : ℝˣ) (u : Dual ℝ A) :
    planeChartSum θ c K ν m a dx dw dy T.separated T.level t u =
      ∑' i, planeFiniteWeight θ K ν m a i * realPlaneIntegral θ c dx dw dy i
        (realPlaneAction θ c t u (T.onSpace (σ) (realPlaneBlock θ c))) := by
  unfold planeChartSum chartLevelSum fiberSeries
  apply tsum_congr
  intro i
  rw [realPlaneIntegral_action θ c dx dw dy hc, ← mul_assoc]
  rfl

/-- It suffices to expand the discrepancy on the unit patch and bound it on
modulated dilations of real Schwartz functions. -/
theorem mass_eq_of_bounded_planeDiscrepancy [IsSimpleRing D] [Nonempty ι]
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]
    (hθ : θ.IsSecondKind) (hc : ∀ i, θ (c i) = c i) (hK : IsCompact K) (ho : IsOpen K)
    (hν : ∀ i, ∀ᵐ x ∂ν i, planeValueOver θ c Af x = finiteLevel θ i)
    (L : (X → ℂ) → ℂ)
    (hL : ∀ φ : X → ℂ, Continuous φ → HasCompactSupport φ →
      (∀ p : X, ¬ IsUnit p.2.1 → φ p = 0) →
      L φ = ∑' i, planeFiniteWeight θ K ν m a i * realPlaneIntegral θ c dx dw dy i φ)
    (hbound : ∀ φ : SchwartzMap X ℂ, ∃ M : ℝ, ∀ t : ℝˣ, 0 < (t : ℝ) →
      ∀ u, ‖L (realPlaneAction θ c t u φ)‖ ≤ M)
    (i : rationalLevels θ) (hs : ∃ x ∈ K, x ∈ (ν i).support) (hfin : ν i K ≠ ⊤) : m i = a := by
  obtain ⟨T,hf⟩ := BlockChartTest.exists_normalized θ.realSkew dx dw dy
  have hq := realPlaneBlock_smooth θ c
  obtain ⟨M,hM⟩ := hbound (T.schwartz (σ) (realPlaneBlock θ c) hq)
  refine mass_eq_of_planeChartSum θ c K ν m a dx dw dy T.separated T.level hθ hc hK ho hν hf
    T.level_compact T.level_smooth.continuous.continuousAt (T.level_zero.trans_ne one_ne_zero)
    (M := M) ?_ i hs hfin
  intro t ht u
  rw [planeChartSum_eq_action_series θ c dx dw dy K ν m a hc, ← hL _ (realPlaneAction_continuous θ c t u
    (T.smooth_onSpace _ _ hq).continuous) (realPlaneAction_compact θ c t u
    (T.compact_onSpace _ _ hq.continuous)) (plane_action_singular θ c T t u)]
  exact hM t ht u

end Langlands.Global.WeilSiegel
