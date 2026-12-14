import Langlands.Global.HermitianKernelBound
import Langlands.Global.ChartKernelExtension
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Passing from regular chart limits to a full frame kernel limit -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField Filter Topology Set
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
open Langlands.Automorphic.CuspidalWhittaker

variable {r d : ℕ}
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
    (a : rationalLevels σ) (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Z" => ((A × A × A) × (Bf × Bf × Bf))
local notation "μ₀" => frameHaar b
local notation "Q" => adelicFramePhase σ a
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

/-- The errors are bounded in norm by the real parts of integrable tests
which vanish in the limit under both integral and phase series domination. -/
def HasFrameErrorMajorant (f : Z → ℂ) (u : ℕ → Z → ℂ) : Prop :=
  ∃ g : ℕ → Z → ℂ, (∀ n, Integrable (g n) μ₀) ∧ (∀ n z, ‖f z - u n z‖ ≤ (g n z).re) ∧
    (∀ᵐ z ∂μ₀, Tendsto (fun n => g n z) atTop (𝓝 0)) ∧
    (∃ h : Z → ℝ, Integrable h μ₀ ∧ ∀ n z, ‖g n z‖ ≤ h z) ∧
    ∃ C : symmetricFrequency σ → ℝ, Summable C ∧ ∀ n t, ‖framePhaseIntegral b σ a (g n) t‖ ≤ C t

private theorem phase_series_tendsto_zero (g : ℕ → Z → ℂ) (hi : ∀ n, Integrable (g n) μ₀)
    (ht : ∀ᵐ z ∂μ₀, Tendsto (fun n => g n z) atTop (𝓝 0))
    {h : Z → ℝ} (hh : Integrable h μ₀) (hb : ∀ n z, ‖g n z‖ ≤ h z)
    {C : symmetricFrequency σ → ℝ} (hs : Summable C)
    (hc : ∀ n t, ‖framePhaseIntegral b σ a (g n) t‖ ≤ C t) :
    Tendsto (fun n => phaseIntegralSeries μ₀ Q (g n)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => ∫ z, g n z ∂μ₀) atTop (𝓝 (∫ _z : Z, (0 : ℂ) ∂μ₀)) :=
    tendsto_integral_of_dominated_convergence h (fun n => (hi n).aestronglyMeasurable) hh
      (fun n => ae_of_all _ (hb n)) ht
  have h1 (t : symmetricFrequency σ) : Tendsto (fun n => framePhaseIntegral b σ a (g n) t)
      atTop (𝓝 (0 : ℂ)) := by
    let p := fun z => (((Q t z)⁻¹ : Circle) : ℂ)
    have hp : Continuous p := continuous_subtype_val.comp (continuous_adelicFramePhase σ a t).inv
    rw [← integral_zero Z ℂ (μ := μ₀)]
    apply tendsto_integral_of_dominated_convergence h
      (fun n => (hi n).aestronglyMeasurable.mul hp.aestronglyMeasurable) hh
    · exact fun n => ae_of_all _ fun z => by simpa [p] using hb n z
    · filter_upwards [ht] with z hz using by simpa using hz.mul_const (p z)
  have h2 := tendsto_tsum_of_dominated_convergence (g := fun _ => (0 : ℂ)) hs h1
    (Eventually.of_forall hc)
  simpa only [integral_zero, tsum_zero, add_zero, phaseIntegralSeries, framePhaseIntegral] using h0.add h2

variable [Nontrivial B] (hu : ∀ t : rationalLevels σ, t ≠ 0 → IsUnit (t : B))

include hu in
theorem HasFrameErrorMajorant.kernelError {ι : Type*} {l : Filter ι}
    {k : ι → RowVector ℚ r → ℂ} (hk : IsLevelApproximation l k)
    {f : Z → ℂ} {u : ℕ → Z → ℂ} (he : HasFrameErrorMajorant σ a b f u) :
    HasVanishingKernelError μ₀ l (fun i => frameKernelWeight σ a c (k i)) f u := by
  obtain ⟨g, hi, hdom, ht, ⟨h, hh, hb⟩, C, hs, hc⟩ := he
  let v := fun n i z => g n z * frameKernelWeight σ a c (absLevelKernel (k i)) z
  have hv (n i) : Integrable (v n i) μ₀ := integrable_frameKernelWeight_mul σ a c b _
    (hk.abs.1 i).1 (hk.abs.1 i).2.1 _ (hi n)
  refine ⟨fun n i z => (v n i z).re, fun n i => (hv n i).re, fun n i z => ?_,
    fun n => (phaseIntegralSeries μ₀ Q (g n)).re, ?_, fun n => ?_⟩
  · have him : (frameKernelWeight σ a c (absLevelKernel (k i)) z).im = 0 := by
      unfold frameKernelWeight periodization absLevelKernel
      rw [← Complex.ofReal_tsum, Complex.ofReal_im]
    dsimp only [v]
    rw [norm_mul, Complex.mul_re, him, mul_zero, sub_zero]
    exact mul_le_mul (hdom n z) (norm_periodization_le_absLevelKernel _ (hk.1 i).1
      (hk.1 i).2.1 _) (norm_nonneg _) ((norm_nonneg _).trans (hdom n z))
  · exact (Complex.continuous_re.continuousAt.tendsto.comp
      (phase_series_tendsto_zero σ a b g hi ht hh hb hs hc))
  · have hs' := Summable.of_norm_bounded hs (hc n)
    let D := frameLevelDensity σ a c b (g n) (hi n)
    have hD := isFrameLevelDensity_of_summable σ a c b hu (g n) (hi n) hs'
    dsimp only
    rw [← frameLevelDensity_origin σ a c b hu (g n) (hi n) hs']
    refine (Complex.continuous_re.continuousAt.tendsto.comp (hk.abs.tendsto D)).congr fun i => ?_
    refine Eq.trans ?_ (integral_re (hv n i)).symm
    exact congrArg Complex.re (frameKernelIntegral_eq_of_density σ a c b _ D hD _
      (hk.abs.1 i).1 (hk.abs.1 i).2.1).symm

include hu in
/-- A compact-test limit inside a chart extends to every compact test if
the chart cutoffs have summably dominated phase errors. -/
theorem isFrameKernelLimit_of_chart (S : Set Z) (ξ : Measure Z) (m : ℂ)
    {k : LevelNeighborhood r → RowVector ℚ r → ℂ} (hk : IsLevelApproximation atBot k)
    (hl : ∀ f : Z → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ S →
      Integrable f ξ ∧ Tendsto (fun i => m * frameKernelIntegral σ a c b f (k i)) atBot
        (𝓝 (∫ x, f x ∂ξ)))
    (ha : ∀ f : Z → ℂ, Continuous f → HasCompactSupport f → ∃ u : ℕ → Z → ℂ,
      (∀ n, Continuous (u n) ∧ HasCompactSupport (u n) ∧ tsupport (u n) ⊆ S) ∧
      (∀ z, u 0 z = 0) ∧ (∀ n z, ‖u n z‖ ≤ ‖f z‖) ∧
      (∀ᵐ z ∂ξ, Tendsto (fun n => u n z) atTop (𝓝 (f z))) ∧ HasFrameErrorMajorant σ a b f u) :
    IsFrameKernelLimit b σ a c ξ m := by
  let : (atBot : Filter (LevelNeighborhood r)).NeBot := levelNeighborhood_neBot r
  refine ⟨k, hk, fun f hf hs => ?_⟩
  obtain ⟨u, huc, h0, hb, ht, he⟩ := ha f hf hs
  have hv (n) := hl (u n) (huc n).1 (huc n).2.1 (huc n).2.2
  refine (he.kernelError σ a c b hu hk).extend m hf.aestronglyMeasurable h0 hb ht
    (fun i => integrable_frameKernelWeight_mul σ a c b _ (hk.1 i).1 (hk.1 i).2.1 _
      (hf.integrable_of_hasCompactSupport hs)) (fun n => (hv n).1)
    (fun n i => integrable_frameKernelWeight_mul σ a c b _ (hk.1 i).1 (hk.1 i).2.1 _
      ((huc n).1.integrable_of_hasCompactSupport (huc n).2.1)) (fun n => (hv n).2) ?_
  intro n
  have hsub : tsupport (fun z => (‖u n z‖ : ℂ)) ⊆ tsupport (u n) := by
    apply closure_mono
    intro z hz h
    exact hz (by simp [h])
  exact (hl _ (Complex.continuous_ofReal.comp (huc n).1.norm)
    ((huc n).2.1.norm.comp_left Complex.ofReal_zero) (hsub.trans (huc n).2.2)).2

end Langlands.Global.WeilSiegel
