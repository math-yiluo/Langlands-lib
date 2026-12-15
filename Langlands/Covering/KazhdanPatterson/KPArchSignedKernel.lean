import Langlands.Covering.KazhdanPatterson.KPArchSmoothAverage

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Function
open scoped Classical Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.KazhdanPatterson.KPArchRadial

open Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.TraceFormula.ArchimedeanUnitary

variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  (P : ArchimedeanPlaceModel K 𝕜)
  [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
local notation "Test" => SmoothCompactKernel K 2
local notation "G" => InfiniteAdelicGL K 2
local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜
local notation "q" => KPArchFactors.q (factors P)
open NumberField
open scoped _root_.InnerProductSpace
variable [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]

/-- The signed projected correlations as one smooth compact kernel. -/
def signedKernel (s : KPSplitPair K) : Test :=
  biTest P (splitCorr P μ s.first s.common) + s.coeff • biTest P (splitCorr P μ s.second s.common)

theorem signedKernel_apply (s : KPSplitPair K) (g : G) :
    (signedKernel P μ s).val.val g = biAverage P (splitCorr P μ s.first s.common) g +
      s.coeff * biAverage P (splitCorr P μ s.second s.common) g := by
  rw [← biTest_apply, ← biTest_apply]
  rfl

theorem signedKernel_invariant (s : KPSplitPair K) : BiInvariant P (signedKernel P μ s).val.val := by
  refine ⟨ArchimedeanGL.continuous K 2 _, fun k l g => ?_⟩
  simp only [signedKernel_apply, biAverage_mul]

section Shear
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ν : Measure 𝕜) [ν.IsAddHaarMeasure]

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace U] [BorelSpace U] in
theorem integrable_shear (f : Test) (u : G) : Integrable (fun x => f.val.val (upper P x * u)) ν := by
  apply ((ArchimedeanGL.continuous K 2 f.val).comp
    ((continuous_upper P).mul continuous_const)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    ((f.property.isCompact.mul (isCompact_singleton (x := u⁻¹))).image (continuous_upperEntry P))
  intro x hx
  exact ⟨upper P x, ⟨_, subset_tsupport _ hx, _, mem_singleton _, mul_inv_cancel_right _ _⟩,
    by simp [upperEntry, upper]⟩

theorem signedKernel_shear (s : KPSplitPair K)
    (h : let t := s.tests K (factors P)
         placeMass P μ (unitaryLaw P) t.1 + s.coeff * placeMass P μ (unitaryLaw P) t.2 = 0)
    (u : G) (k l : U) :
    (∫ x, (signedKernel P μ s).val.val (compact P k * (upper P x * q u) * compact P l) ∂ν) = 0 := by
  have hi (f : Test) : Integrable (fun x => biAverage P f (upper P x * q u)) ν := by
    simpa only [biTest_apply] using integrable_shear P ν (biTest P f) (q u)
  simp only [signedKernel_apply, biAverage_mul]
  rw [integral_add (hi _) ((hi _).const_mul _), integral_const_mul, integral_biAverage, integral_biAverage]
  exact singular_cancel P μ ν (unitaryLaw P) s h u

end Shear

private theorem signed_pairing (s : KPSplitPair K) {b : G → ℂ} (hb : Continuous b) :
    (∫ g, (signedKernel P μ s).val.val g * b g ∂μ) =
      (∫ g, biAverage P (splitCorr P μ s.first s.common) g * b g ∂μ) +
      s.coeff * ∫ g, biAverage P (splitCorr P μ s.second s.common) g * b g ∂μ := by
  have hi (f : Test) : Integrable (fun g => biAverage P f g * b g) μ := by
    simp only [← biTest_apply]
    exact ((ArchimedeanGL.continuous K 2 (biTest P f).val).mul hb).integrable_of_hasCompactSupport
      (biTest P f).property.mul_right
  simp only [signedKernel_apply, add_mul, mul_assoc]
  rw [integral_add (hi _) ((hi _).const_mul _), integral_const_mul]

set_option maxHeartbeats 200000 in
private theorem signed_operator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {π : G →* (E →L[ℂ] E)} (hπ : IsUnitaryRepresentation π)
    (Q : Submodule ℂ E) [CompleteSpace Q] (s : KPSplitPair K)
    (T : Test → (E →L[ℂ] E))
    (hT : ∀ f x y, ⟪y, T f x⟫_ℂ = ∫ g, biAverage P (correlation μ f) g *
      ⟪Q.starProjection y, π g (Q.starProjection x)⟫_ℂ ∂μ) :
    let t := s.tests K (factors P)
    T t.1 + s.coeff • T t.2 = Q.starProjection * integratedKernel μ π hπ (signedKernel P μ s) *
      Q.starProjection := by
  intro t
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  have hc : Continuous (fun z : G × E => π z.1 z.2) := hπ.1
  have ho : Continuous (fun g : G => π g (Q.starProjection x)) :=
    hc.comp (continuous_id.prodMk continuous_const)
  let f := signedKernel P μ s
  have hi : Integrable (fun g => f.val.val g • π g (Q.starProjection x)) μ :=
    ((ArchimedeanGL.continuous K 2 f.val).smul ho).integrable_of_hasCompactSupport f.property.smul_right
  rw [add_apply, smul_apply, inner_add_right, inner_smul_right,
    hT, hT, mul_apply_eq_comp, mul_apply_eq_comp, ← Submodule.inner_starProjection_left_eq_right,
    integratedKernel_isIntegratedOperator μ π hπ f (Q.starProjection x), ← integral_inner hi]
  simp only [inner_smul_right]
  have hb : Continuous (fun g : G => ⟪Q.starProjection y, π g (Q.starProjection x)⟫_ℂ) :=
    continuous_const.inner ho
  exact (signed_pairing P μ s hb).symm

/-- On the ordinary spherical subspace, the signed kernel realizes the sum of the two projected squares. -/
theorem signedKernel_ambient [CompactSpace (AdeleQuotient K)] (V : Finset (Global.FinitePlace K))
    (s : KPSplitPair K) :
    let t := s.tests K (factors P)
    let Q := kpAmbientSphericalProjection K 1 V
    let π := kpAmbientArchAction K 1
    kpAmbientArchSquare K 1 V μ t.1 + s.coeff • kpAmbientArchSquare K 1 V μ t.2 =
      Q * integratedKernel μ π (kpAmbientArchAction_unitary K 1) (signedKernel P μ s) * Q := by
  intro t Q π
  let S := kpAmbientSphericalSpace K 1 V
  let : CompleteSpace S := ambientSphericalComplete K 1 V
  exact signed_operator P μ (kpAmbientArchAction_unitary K 1) S s
    (kpAmbientArchSquare K 1 V μ) (inner_ambient_biAverage P μ V)

end Langlands.KazhdanPatterson.KPArchRadial
