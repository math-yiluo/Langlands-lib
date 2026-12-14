import Langlands.Global.HermitianPhaseSummability
import Langlands.Global.UnitBallTemperateGrowth

/-! # Uniform phase estimates for translates of a Hermitian test -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura
open scoped TensorProduct ComplexConjugate

namespace Langlands.Global.WeilSiegel

open scoped ENNReal Pointwise
open Metric

/-- The factor in the absolute sum estimate for the nonzero frequencies. -/
def phaseSumFactor (n : ℕ) : ℝ := 3 * ((3 ^ (4 * n) + 3 ^ (3 * n)) * 2 ^ (8 * n))

private theorem growth_of_integral_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ξ : Measure E)
    (φ : E → ℝ) (hφ : ∀ x, 0 ≤ φ x) (hball : ∀ x, ‖x‖ < 1 → 1 ≤ φ x)
    (hi : ∀ u, Integrable (fun x => φ (u + x)) ξ) {M : ℝ}
    (hm : ∀ u, ‖∫ x, (φ (u + x) : ℂ) ∂ξ‖ ≤ M) : ξ.HasTemperateGrowth := by
  refine hasTemperateGrowth_of_unitBall ξ (C := ENNReal.ofReal M) ENNReal.ofReal_ne_top ?_
  intro x
  have hb := hm (-x)
  rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs] at hb
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hb))
  rw [ofReal_integral_eq_lintegral_ofReal (hi _) (ae_of_all _ fun z => hφ _),
    ← one_mul (ξ _), ← lintegral_indicator_const measurableSet_ball]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ ball x 1
  · rw [Set.indicator_of_mem hz, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hball _ (by simpa [mem_ball, dist_eq_norm, sub_eq_neg_add] using hz))
  · simp [hz]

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
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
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
local notation "Q" => adelicFramePhase σ a

private theorem overlap_shift (f : Z → ℂ) (x z : Z) :
    phaseOverlap μ₀ (shiftedFrameTest f x) z = phaseOverlap μ₀ f z := by
  unfold phaseOverlap shiftedFrameTest
  rw [← integral_add_left_eq_self (μ := μ₀) (fun u => ‖f u‖ * ‖f (u + z)‖) x]
  simp only [add_assoc]

private theorem overlap_fourier_shift (f : Z → ℂ) (x z : Z) :
    phaseOverlap μ₀ (F (shiftedFrameTest f x)) z = phaseOverlap μ₀ (F f) z := by
  simp [phaseOverlap, fourier_shiftedFrameTest]

private theorem common_overlap {f g : Z → ℂ} (hf : IsFrameBoxDominated f)
    (hi : Integrable f μ₀) (hg : IsFrameBoxDominated g) (hj : Integrable g μ₀) (m : ℕ) :
    ∃ U : AddSubgroup Bf, IsCompact (U : Set Bf) ∧ ∃ C : ℝ, 0 ≤ C ∧
      HasOverlapBound μ₀ (frameDisplacements U) m C f ∧
      HasOverlapBound μ₀ (frameDisplacements U) m C g := by
  obtain ⟨U, hU, C, hC, ho⟩ := exists_frame_overlap b f hf hi m
  obtain ⟨V, hV, D, _, ho'⟩ := exists_frame_overlap b g hg hj m
  refine ⟨U ⊔ V, ?_, max C D, le_max_of_le_left hC, ⟨?_, fun z => le_max_of_le_left (ho.2 z)⟩,
    ⟨?_, fun z => le_max_of_le_right (ho'.2 z)⟩⟩
  · have he : ((U ⊔ V : AddSubgroup Bf) : Set Bf) = (U : Set Bf) + (V : Set Bf) := by
      ext x
      exact AddSubgroup.mem_sup
    rw [he]
    exact hU.add hV
  · have h : U ≤ U ⊔ V := le_sup_left
    exact fun z hz => ho.1 z fun hx => hz ⟨h hx.1, h hx.2.1, h hx.2.2⟩
  · have h : V ≤ U ⊔ V := le_sup_right
    exact fun z hz => ho'.1 z fun hx => hz ⟨h hx.1, h hx.2.1, h hx.2.2⟩

private theorem continuous_section {W : Type} [TopologicalSpace W] (p : W → W → Circle)
    (hp : Continuous fun z : W × W => p z.1 z.2) (x : W) : Continuous fun y => (p x y : ℂ) :=
  continuous_subtype_val.comp (hp.comp (continuous_const.prodMk continuous_id))

variable [IsSimpleRing B]

private theorem shifted_inversion (ha : IsUnit (a : B)) (f : Z → ℂ)
    (hf : IsFrameRowTest b f) (hF : IsFrameRowTest b (F f)) (x z : Z) :
    (∫ y, F (shiftedFrameTest f x) y * conj (P z y : ℂ) ∂μ₀) = shiftedFrameTest f x z := by
  rw [shiftedFrameTest, ← frameFourier_inversion b σ a ha f hf hF (x + z)]
  simp only [fourier_shiftedFrameTest, adelicFramePairing_add_left, Circle.coe_mul, map_mul,
    mul_assoc]

/-- One bound for the phase series of all translates, without imposing a
common Schwartz majorant on the translated functions. -/
theorem exists_bound_shifted_phaseIntegralSeries (ha : IsUnit (a : B)) (hσ : σ.IsSecondKind)
    (hdiv : ∀ u : B, u ≠ 0 → IsUnit u) (f : Z → ℂ)
    (hc : Continuous f) (hf : IsFrameBoxDominated f)
    (hc' : Continuous (F f)) (hf' : IsFrameBoxDominated (F f)) :
    ∃ M : ℝ, ∀ x : Z, ‖phaseIntegralSeries μ₀ Q (shiftedFrameTest f x)‖ ≤ M := by
  have h := isFrameRowTest_of_box b f hc hf
  have h' := isFrameRowTest_of_box b _ hc' hf'
  obtain ⟨U, hU, C, hC, ho, ho'⟩ := common_overlap b hf h.2.1 hf' h'.2.1 (finrank ℝ X + 1)
  obtain ⟨δ, hδ, hgap⟩ := exists_graph_gap U hU
  let M := frameDecayConstant b δ C f
  refine ⟨‖∫ z, f z ∂μ₀‖ + phaseSumFactor (finrank ℝ σ.realSkew) * M, fun x => ?_⟩
  let g := shiftedFrameTest f x
  have hg : Continuous g := hc.comp (continuous_const.add continuous_id')
  have hgi : Integrable g μ₀ := (measurePreserving_add_left μ₀ x).integrable_comp_of_integrable h.2.1
  have hFg : Continuous (F g) := by
    have he : F g = fun y => F f y * conj (P x y : ℂ) := funext (fourier_shiftedFrameTest b σ a f x)
    rw [he]
    exact hc'.mul (Complex.continuous_conj.comp (continuous_section P (continuous_adelicFramePairing σ a) x))
  have hFgi : Integrable (F g) μ₀ := by
    apply h'.2.1.norm.mono' hFg.aestronglyMeasurable
    exact ae_of_all _ fun y => by simp [g, fourier_shiftedFrameTest]
  have hM : frameDecayConstant b δ C g = M := by
    unfold M frameDecayConstant g shiftedFrameTest
    rw [integral_add_left_eq_self (fun z => ‖f z‖)]
  have hd := hasGraphDecay_framePhaseIntegral b σ a U hσ hU.measurableSet hδ hC g
    hg.measurable hgi hFg.measurable hFgi (shifted_inversion b σ a ha f h h' x)
    (by simpa only [HasOverlapBound, g, overlap_shift] using ho)
    (by simpa only [HasOverlapBound, g, overlap_fourier_shift] using ho')
  rw [hM] at hd
  have hM₀ : 0 ≤ M := le_max_of_le_right (Real.sqrt_nonneg _)
  obtain ⟨hs, he⟩ := summable_of_graph_decay σ U hσ hdiv hU hδ hM₀ hgap _ hd
  change ‖(∫ z, g z ∂μ₀) + ∑' t, framePhaseIntegral b σ a g t‖ ≤ _
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_tsum_le_tsum_norm hs.norm).trans ?_))
  · rw [show (∫ z, g z ∂μ₀) = ∫ z, f z ∂μ₀ from integral_add_left_eq_self f x]
  · simpa only [phaseSumFactor, mul_assoc] using he

/-- A positive test majorizing the unit ball gives temperate growth of any
measure realizing the phase integral formula on its real translates. -/
theorem hasTemperateGrowth_of_shifted_phaseIntegralSeries (ha : IsUnit (a : B))
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u) (f : Z → ℂ)
    (hc : Continuous f) (hf : IsFrameBoxDominated f)
    (hc' : Continuous (F f)) (hf' : IsFrameBoxDominated (F f))
    (ξ : Measure X) (φ : X → ℝ) (hφ : ∀ x, 0 ≤ φ x) (hball : ∀ x, ‖x‖ < 1 → 1 ≤ φ x)
    (hi : ∀ u, Integrable (fun x => φ (u + x)) ξ) (c : ℂ)
    (he : ∀ u, (∫ x, (φ (u + x) : ℂ) ∂ξ) = c * phaseIntegralSeries μ₀ Q (shiftedFrameTest f (u, 0))) :
    ξ.HasTemperateGrowth := by
  obtain ⟨M, hM⟩ := exists_bound_shifted_phaseIntegralSeries b σ a ha hσ hdiv f hc hf hc' hf'
  apply growth_of_integral_bound ξ φ hφ hball hi (M := ‖c‖ * M)
  intro u
  rw [he, norm_mul]
  exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)

end Langlands.Global.WeilSiegel
