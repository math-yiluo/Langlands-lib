import Langlands.Covering.KazhdanPatterson.KPFixedCentreInfiniteDetection
import Langlands.TraceFormula.MatchedAdelicArchimedeanConvolution

/-! # Smooth convolution witnesses for the ordinary source -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure Global Automorphic
open Langlands.TraceFormula ArchimedeanGL ArchimedeanUnitary
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped Classical CompactlySupported

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "I" => NumberField.InfinitePlace K
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "G" => InfiniteAdelicGL K (r+1)
private local instance {F : Type} [CommRing F] [TopologicalSpace F] (n : ℕ) :
    MeasurableSpace (GeneralLinear n F) := borel _
private local instance {F : Type} [CommRing F] [TopologicalSpace F] (n : ℕ) :
    BorelSpace (GeneralLinear n F) := ⟨rfl⟩

/-- The family of local convolution values at infinity, extended by finite spherical units. -/
def kpSourceConvolution {μ : ∀ v : I, Measure (GeneralLinear (r+1) v.Completion)}
    (B : ∀ v : I, SmoothInfiniteLocalConvolution v (r+1) (μ v)) : ∀ w : V, (L) w → ℂ
  | .inl v => kpTraceLinearTailUnit (.inl v)
  | .inr v => (B v).value

variable {μ : ∀ v : NumberField.InfinitePlace K, Measure (GeneralLinear (r+1) v.Completion)}

theorem kpSourceConvolution.test (B : ∀ v : I, SmoothInfiniteLocalConvolution v (r+1) (μ v)) (v : I) :
    Continuous (kpSourceConvolution B (.inr v)) ∧ HasCompactSupport (kpSourceConvolution B (.inr v)) :=
  ⟨(B v).value.continuous,(B v).value.hasCompactSupport⟩

theorem kpSourceConvolution.realizes (B : ∀ v : I, SmoothInfiniteLocalConvolution v (r+1) (μ v)) :
    RealizesKPSourceKernel (kpSourceConvolution B)
      (archimedeanSmoothTensor (fun v => (B v).value) (fun v => (B v).value_smooth)) := by
  intro x
  change _ = ∏ v, (B v).value (infiniteAdelicGLCoordinates K (r+1) x v)
  refine Finset.prod_congr rfl fun v _ => ?_
  exact congrArg (B v).value (Units.ext (Matrix.ext fun _ _ => rfl))

local notation "ν" => leftHaarMeasure K (r+1)

private theorem exists_convolution_kernel
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : G →* (H →L[ℂ] H)) (hu : IsIrreducibleUnitaryRepresentation π)
    (T : SmoothCompactKernel K (r+1) → (H →L[ℂ] H))
    (hint : ∀ g, IsIntegratedOperator ν π g (T g))
    (htc : ∀ g, IsTraceClass (T g))
    (m : ∀ v : I, Measure (GeneralLinear (r+1) v.Completion)) [∀ v, (m v).IsHaarMeasure] :
    ∃ B : ∀ v : I, SmoothInfiniteLocalConvolution v (r+1) (m v),
      ∃ g : SmoothCompactKernel K (r+1), RealizesKPSourceKernel (kpSourceConvolution B) g ∧
        operatorTrace (T g) ≠ 0 := by
  let δ := infiniteAdelicProductHaar K (r+1) m
  have : δ.IsHaarMeasure := isHaarMeasure_infiniteAdelicProductHaar K (r+1) m
  let : SecondCountableTopology G := infiniteGL_secondCountableTopology K (r+1)
  have hc (x : H) : Continuous fun y => (π) y x := hu.1.1.comp (continuous_id.prodMk continuous_const)
  have hn (y : G) (x : H) : ‖(π) y x‖ = ‖x‖ :=
    (LinearMap.norm_map_iff_inner_map_map ((π) y)).mpr (hu.1.2 y) x
  have hm (x : H) : AEStronglyMeasurable (fun y => (π) y x) δ := (hc x).aestronglyMeasurable
  let c := haarScalarFactor δ ν
  have he (g : SmoothCompactKernel K (r+1)) (hg : Integrable g.val.val δ) :
      integratedIsometricAction δ π hn hm g.val.val hg = (c : ℂ) • (T) g := by
    ext1 x
    change (∫ y, g.val.val y • (π) y x ∂δ) = (c : ℂ) • (T) g x
    have hδ : δ = c • ν := isMulLeftInvariant_eq_smul δ ν
    rw [hint g x, hδ, integral_smul_nnreal_measure,
      NNReal.smul_def, Complex.coe_smul]
  have ht : HasSmoothKernelTraceClass K (r+1) δ π hn hm := by
    intro g hg
    rw [he]
    exact isTraceClass_smul _ _ (htc g)
  obtain ⟨l,b,f,hf,hfi,_,hne⟩ := archimedeanTensorTraceDetection K (r+1) m π hn hm hc hu.2 ht
    (ContinuousLinearMap.id ℂ H) Function.surjective_id
  let B (v : I) : SmoothInfiniteLocalConvolution v (r+1) (m v) :=
    ⟨l v,b v,f v,(hf v).1,(hf v).2.1,(hf v).2.2.1,(hf v).2.2.2⟩
  let g := archimedeanSmoothTensor f (fun v => (hf v).2.2.1)
  refine ⟨B,g,kpSourceConvolution.realizes B,?_⟩
  rw [ContinuousLinearMap.comp_id] at hne
  change operatorTrace (integratedIsometricAction δ π hn hm g.val.val hfi) ≠ 0 at hne
  rw [he g hfi,operatorTrace_smul _ _ (htc g)] at hne
  exact right_ne_zero_of_mul hne

variable [CompactSpace (AdeleQuotient K)] (S : KPLinearIndex K r)

/-- For any local Haar measures at infinity there are smooth compact convolutions
whose product has nonzero trace on the infinite factor of the source. -/
theorem HasKPInfiniteSourceTrace.exists_convolutions
    (m : ∀ v : I, Measure (GeneralLinear (r+1) v.Completion)) [∀ v, (m v).IsHaarMeasure] :
    ∃ B : ∀ v : I, SmoothInfiniteLocalConvolution v (r+1) (m v),
      HasKPInfiniteSourceTrace S (kpSourceConvolution B) :=
  exists_convolution_kernel (kpLinearInfiniteRepresentation S)
    (kpLinearInfiniteRepresentation_irreducible S) (kpLinearInfiniteOperator S)
    (kpLinearInfiniteOperator_integrated S) (kpLinearInfiniteOperator_traceClass S) m

/-- In particular, some continuous compactly supported family at infinity
detects the given ordinary source. -/
theorem HasKPInfiniteSourceTrace.exists_family :
    ∃ fArch : ∀ w : V, (L) w → ℂ, HasKPInfiniteSourceTrace S fArch ∧
      ∀ v : I, Continuous (fArch (.inr v)) ∧ HasCompactSupport (fArch (.inr v)) := by
  have : ∀ v : I, LocallyCompactSpace (GeneralLinear (r+1) v.Completion) :=
    fun v => (kpTrace_place_topology K (r+1) (.inr v)).2.1
  let m : ∀ v : I, Measure (GeneralLinear (r+1) v.Completion) := fun _ => Measure.haar
  have : ∀ v, (m v).IsHaarMeasure := fun v => by unfold m; infer_instance
  obtain ⟨B,h⟩ := HasKPInfiniteSourceTrace.exists_convolutions S m
  exact ⟨_,h,kpSourceConvolution.test B⟩

end Langlands.KazhdanPatterson
