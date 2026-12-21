import Langlands.Covering.KazhdanPatterson.KPBlockScalarAction
import Langlands.Global.ArchimedeanConvolution

/-! # Central averaging for compact induction on a fixed slice -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open scoped Classical NNReal InnerProductSpace Matrix.Norms.Operator
open MeasureTheory NumberField

namespace Langlands.KazhdanPatterson
open Langlands.GeneralLinear Langlands.Global Langlands.Analysis GeneralLinearResidual
open Langlands.TraceFormula.RestrictedTensor AdelicBlockDeterminantCharacter PositiveRealTorus
open Langlands.Global.ArchimedeanGL Langlands.TraceFormula Langlands.TraceFormula.ArchimedeanUnitary

/-- Integrate first in the direction of a section of a real height. The
outer integral uses a slab of unit width with the original Haar normalization. -/
theorem kpIntegral_height_slab {G E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (m : Measure G) [SFinite m] [m.IsMulLeftInvariant] (d : G → ℝ) (hd : Measurable d)
    (z : ℝ → G) (hz : Measurable z) (h : ∀ t g, d (z t * g) = t + d g)
    (F : G → E) (hF : Integrable F m) :
    (∫ g, F g ∂m) = ∫ g in d ⁻¹' Set.Icc 0 1, ∫ t, F (z t * g) ∂volume ∂m := by
  let A (g : G) := Set.Icc (d g - 1) (d g)
  let T (t : ℝ) (g : G) := (A g).indicator (fun _ => F g) t
  have hm : AEStronglyMeasurable (Function.uncurry T) (volume.prod m) := by
    have hs : MeasurableSet {p : ℝ × G | p.1 ∈ A p.2} :=
      (measurableSet_le ((hd.comp measurable_snd).sub_const 1) measurable_fst).inter
        (measurableSet_le measurable_fst (hd.comp measurable_snd))
    exact hF.aestronglyMeasurable.comp_snd.indicator hs
  have hv (g : G) : volume.real (A g) = 1 := by
    rw [Real.volume_real_Icc_of_le (by linarith : d g - 1 ≤ d g)]
    ring
  have hi : Integrable (Function.uncurry T) (volume.prod m) := by
    refine (integrable_prod_iff' hm).2 ⟨Filter.Eventually.of_forall fun g => ?_, ?_⟩
    · exact (integrableOn_const (s := A g) (C := F g) isCompact_Icc.measure_lt_top.ne).integrable_indicator
        measurableSet_Icc
    · refine hF.norm.congr (Filter.Eventually.of_forall fun g => ?_)
      change ‖F g‖ = ∫ t, ‖(A g).indicator (fun _ => F g) t‖
      simp only [norm_indicator_eq_indicator_norm, integral_indicator_const _ (s := A g) measurableSet_Icc,
        hv, one_smul]
  have hp : MeasurePreserving (fun p : ℝ × G => (p.1, z p.1 * p.2))
      (volume.prod m) (volume.prod m) :=
    (MeasurePreserving.id volume).skew_product (g := fun t g => z t * g)
      ((hz.comp measurable_fst).mul measurable_snd)
      (Filter.Eventually.of_forall fun t => (measurePreserving_mul_left m (z t)).map_eq)
  have hi' : Integrable (Function.uncurry fun t g => T t (z t * g)) (volume.prod m) :=
    hp.integrable_comp_of_integrable hi
  calc
    _ = ∫ g, ∫ t, T t g ∂volume ∂m := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      simp only [T, integral_indicator_const _ (s := A g) measurableSet_Icc, hv, one_smul]
    _ = ∫ t, ∫ g, T t (z t * g) ∂m ∂volume := by
      rw [← integral_integral_swap hi]
      exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
        (integral_mul_left_eq_self (T t) (z t)).symm)
    _ = _ := by
      rw [integral_integral_swap hi', ← integral_indicator (hd measurableSet_Icc)]
      apply integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      have he (t : ℝ) : t ∈ A (z t * g) ↔ d g ∈ Set.Icc 0 1 := by
        simp only [A, Set.mem_Icc, h]
        constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
      by_cases hg : d g ∈ Set.Icc 0 1 <;> simp [T, Set.indicator, he, hg]

variable (K : Type) [Field K] [NumberField K] (n : ℕ)

/-- Positive scalar of log idele norm `t` at infinity. -/
def kpLogScalar (t : ℝ) : InfiniteAdelicGL K n :=
  Matrix.GeneralLinearGroup.scalar (Fin n)
    (PositiveRealIdeles.infinite K (PositiveRealTorus.expUnit (t / (Module.finrank ℚ K : ℝ))))

theorem continuous_kpLogScalar : Continuous (kpLogScalar K n) := by
  have hc : Continuous (Matrix.scalar (Fin n) : InfiniteAdeles K →+* _) := by
    apply continuous_matrix
    intro i j
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
    split <;> fun_prop
  exact (Continuous.units_map (Matrix.scalar (Fin n) : InfiniteAdeles K →+* _).toMonoidHom hc).comp
    ((PositiveRealIdeles.infinite K).continuous.comp
      (PositiveRealTorus.continuous_expUnit.comp (continuous_id.div_const _)))

/-- The logarithm of the archimedean determinant norm divided by the rank. -/
def kpMeanLogDet (g : InfiniteAdelicGL K n) : ℝ := kpSplitLog (infiniteDeterminantNorm K n g) / n

theorem kpMeanLogDet_scalar (hn : 0 < n) (t : ℝ) (g : InfiniteAdelicGL K n) :
    kpMeanLogDet K n (kpLogScalar K n t * g) = t + kpMeanLogDet K n g := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : kpLogScalar K n t = kpInfiniteBlockScalar K n (Multiplicative.ofAdd (n * t)) := by
    change _ = Matrix.GeneralLinearGroup.scalar (Fin n)
      (PositiveRealIdeles.infinite K (PositiveRealTorus.expUnit ((n * t) / (n * (Module.finrank ℚ K : ℝ)))))
    rw [mul_div_mul_left _ _ hn']
    rfl
  rw [kpMeanLogDet, he, map_mul, kpSplitLog_mul, add_div, kpInfiniteBlockScalar_log K n hn,
    mul_div_cancel_left₀ _ hn']
  rfl

/-- Fourier integral in the split direction, with the sign for the
integrated representation and Lebesgue measure in log idele norm. -/
def kpBlockCentralAverage (b : ℝ) (a : SmoothCompactKernel K n) (g : InfiniteAdelicGL K n) : ℂ :=
  ∫ t : ℝ, a.val.val (kpLogScalar K n t * g) * Complex.exp (↑(t * b) * Complex.I)

variable {K n} [MeasurableSpace (InfiniteAdelicGL K n)] [BorelSpace (InfiniteAdelicGL K n)]
  (m : Measure (InfiniteAdelicGL K n)) [m.IsHaarMeasure]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : InfiniteAdelicGL K n →* H →L[ℂ] H) (hπ : IsUnitaryRepresentation π)

private theorem sfinite_of_haar {G : Type*} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] : SFinite μ := by infer_instance

/-- Compute the integrated action on a single vector with given split character. -/
theorem integratedKernel_eq_kpBlockCentralAverage (hn : 0 < n) (a : SmoothCompactKernel K n)
    (b : ℝ) (w : H) (hw : ∀ t : ℝ, π (kpLogScalar K n t) w = Complex.exp (↑(t * b) * Complex.I) • w) :
    integratedKernel m π hπ a w = ∫ g in kpMeanLogDet K n ⁻¹' Set.Icc 0 1,
      kpBlockCentralAverage K n b a g • π g w ∂m := by
  let : SecondCountableTopology (InfiniteAdelicGL K n) := infiniteGL_secondCountableTopology K n
  have : SFinite m := sfinite_of_haar m
  have hc : Continuous (fun g => π g w) := hπ.1.comp (continuous_id.prodMk continuous_const)
  have hi : Integrable (fun g => a.val.val g • π g w) m :=
    ((ArchimedeanGL.continuous K n a.val).smul hc).integrable_of_hasCompactSupport a.property.smul_right
  have hd : Continuous (kpMeanLogDet K n) :=
    (kpSplitLog.continuous.comp (infiniteDeterminantNorm K n).continuous).div_const _
  refine (kpIntegral_height_slab m _ hd.measurable _ (continuous_kpLogScalar K n).measurable
    (kpMeanLogDet_scalar K n hn) _ hi).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  change (∫ t : ℝ, a.val.val (kpLogScalar K n t * g) • π (kpLogScalar K n t * g) w) =
    kpBlockCentralAverage K n b a g • π g w
  rw [kpBlockCentralAverage, ← integral_smul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have he : kpLogScalar K n t * g = g * kpLogScalar K n t :=
    Matrix.GeneralLinearGroup.scalar_commute _ _
  dsimp only
  rw [show π (kpLogScalar K n t * g) = π g * π (kpLogScalar K n t) by rw [he, map_mul]]
  change a.val.val (kpLogScalar K n t * g) • π g (π (kpLogScalar K n t) w) = _
  rw [hw, map_smul, mul_smul]

namespace KPCompactInducingData
variable {r : ℕ} {D : Type*} [Group D] [TopologicalSpace D] [SecondCountableTopology D]
  {B : BlockShape (r+1)} {U : Subgroup D}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (I : KPCompactInducingData K B U F)
  (ν : Measure (standardInfiniteCompact K (r+1))) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]

/-- Only one split Fourier integral of the test is needed for the entire slice. -/
theorem test_eq_of_average_eq [MeasurableSpace D] [BorelSpace D] [MeasurableMul D]
    (η : Measure D) [η.IsMulLeftInvariant] (f : D → ℂ) (hf : Integrable f η)
    (hu : ∀ u : U, ∀ d, f (u.val * d) = f d) (a : Fin B.length → ℝ)
    {k l : SmoothCompactKernel K (r+1)}
    (he : kpBlockCentralAverage K (r+1) (intervalCentreForm (fun _ => 1) B.size a) k =
      kpBlockCentralAverage K (r+1) (intervalCentreForm (fun _ => 1) B.size a) l)
    (x : IntervalCentreSpace (fun _ => 1) B.size) :
    (I.rapid ν m).test η f hf k (a + x.val) = (I.rapid ν m).test η f hf l (a + x.val) := by
  let R := I.rapid ν m
  let y := a + x.val
  have hm (v : kpCompactBlockSpace K B ν I.ρ) : AEStronglyMeasurable (fun d => R.τ y d v) η :=
    (R.joint.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)).aestronglyMeasurable
  ext1 v
  let w := integratedIsometricAction η (R.τ y) (R.isometry y) hm f hf v
  have hw (u : U) : R.τ y u w = w :=
    integratedIsometricAction_leftFixed η _ _ _ f hf u.val (hu u) v
  have hc := fun t => I.fixedCentre ν m t a x w hw
  change integratedKernel m (R.π y) (R.unitary y) k w = integratedKernel m (R.π y) (R.unitary y) l w
  rw [integratedKernel_eq_kpBlockCentralAverage _ _ _ (Nat.succ_pos r) k _ w hc,
    integratedKernel_eq_kpBlockCentralAverage _ _ _ (Nat.succ_pos r) l _ w hc, he]

end KPCompactInducingData
end Langlands.KazhdanPatterson
