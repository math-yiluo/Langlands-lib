import Langlands.Covering.KazhdanPatterson.KPArchTensorSpace

/-! # Cross correlation of archimedean tensor kernels -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global ArchimedeanGL
open Langlands.TraceFormula Langlands.TraceFormula.ArchimedeanUnitary
open Langlands.Archimedean
open scoped Classical CompactlySupported Manifold ContDiff Matrix.Norms.Operator

/-- The local factor of a cross correlation, with the left Haar convention. -/
def kpCompactCrossCorrelation {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [μ.IsHaarMeasure] (f g : C_c(H, ℂ)) : C_c(H, ℂ) := by
  refine ⟨⟨fun x => ∫ a, star (f a) * g (a * x) ∂μ, ?_⟩, ?_⟩
  · rw [← continuousOn_univ]
    refine continuousOn_integral_of_compact_support f.hasCompactSupport ?_ ?_
    · exact ((f.continuous.comp continuous_snd).star.mul
        (g.continuous.comp (continuous_snd.mul continuous_fst))).continuousOn
    · intro x a _ ha
      rw [image_eq_zero_of_notMem_tsupport ha, star_zero, zero_mul]
  · apply HasCompactSupport.of_support_subset_isCompact
      ((f.hasCompactSupport.prod g.hasCompactSupport).image
        (show Continuous (fun p : H × H => p.1⁻¹ * p.2) from continuous_fst.inv.mul continuous_snd))
    intro x hx
    by_contra hout
    apply hx
    change (∫ a, star (f a) * g (a * x) ∂μ) = 0
    have h (a : H) : star (f a) * g (a * x) = 0 := by
      by_cases hf : f a = 0
      · rw [hf, star_zero, zero_mul]
      by_cases hg : g (a * x) = 0
      · rw [hg, mul_zero]
      exact (hout ⟨(a, a * x), ⟨subset_tsupport f hf, subset_tsupport g hg⟩,
        inv_mul_cancel_left a x⟩).elim
    simp only [h, integral_zero]

variable {K : Type} [Field K] [NumberField K] {n : ℕ}
local notation "I∞" => NumberField.InfinitePlace K
local notation "G" => InfiniteAdelicGL K n
local notation "D" => fun v : I∞ => GeneralLinear n (NumberField.InfinitePlace.Completion v)
local notation "e" => infiniteAdelicGLCoordinates K n
local notation "Test" => SmoothCompactKernel K n
private local instance (v : I∞) : MeasurableSpace ((D) v) := borel _
private local instance (v : I∞) : BorelSpace ((D) v) := ⟨rfl⟩
private local instance (v : I∞) : LocallyCompactSpace ((D) v) := by
  let : LocallyCompactSpace (Matrix (Fin n) (Fin n) v.Completion) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → v.Completion))
  infer_instance
private local instance (v : I∞) : SecondCountableTopology ((D) v) := by
  let : SecondCountableTopology v.Completion := infiniteCompletion_secondCountableTopology K v
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) v.Completion) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → v.Completion))
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) v.Completion)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology
private local instance : SecondCountableTopology G := infiniteGL_secondCountableTopology K n
private local instance : MeasurableSpace G := ArchimedeanGL.borelMeasurableSpace K n
private local instance : BorelSpace G := ArchimedeanGL.borelMeasurableSpace_borelSpace K n

variable (m : Measure (InfiniteAdelicGL K n)) [m.IsHaarMeasure]

section Smooth
local notation "M" => Langlands.Global.ArchimedeanMatrix K n
local notation "Gmodel" => Langlands.Global.ArchimedeanGL K n
local notation "j" => archimedeanGLCoordinates K n
private local instance : MeasurableSpace Gmodel := borel _
private local instance : BorelSpace Gmodel := ⟨rfl⟩
private local instance : CompleteSpace M := inferInstanceAs (CompleteSpace
  (Fin n → Fin n → NumberField.mixedEmbedding.mixedSpace K))
private local instance : LocallyCompactSpace Gmodel :=
  letI : LocallyCompactSpace M := inferInstanceAs (LocallyCompactSpace
    (Fin n → Fin n → NumberField.mixedEmbedding.mixedSpace K))
  (Units.isOpenEmbedding_val (R := M)).locallyCompactSpace
private local instance : SecondCountableTopology Gmodel :=
  letI : SecondCountableTopology M := inferInstanceAs (SecondCountableTopology
    (Fin n → Fin n → NumberField.mixedEmbedding.mixedSpace K))
  (Units.isOpenEmbedding_val (R := M)).isEmbedding.secondCountableTopology

/-- Cross correlation on the full archimedean group as a compact smooth kernel. -/
def kpArchCrossCorrelation (f g : Test) : Test :=
  let toModel (k : Test) : smoothCompactKernels M Gmodel :=
    ⟨k.val.val ∘ (j).symm, k.val.property, k.property.comp_homeomorph (j).symm.toHomeomorph⟩
  let ν : Measure Gmodel := m.map j
  letI : ν.IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map m j
  let w := gardingKernelConvolution (A := M) ν.inv (adjointGardingKernel (toModel f)) (toModel g)
  ⟨⟨w.val ∘ j, by
    change ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℂ) ∞ (fun x : Gmodel => w.val (j ((j).symm x)))
    simpa only [ContinuousMulEquiv.apply_symm_apply] using w.property.1⟩,
    w.property.2.comp_homeomorph (j).toHomeomorph⟩

@[simp] theorem kpArchCrossCorrelation_apply (f g : Test) (x : G) :
    (kpArchCrossCorrelation m f g).val.val x = ∫ a, star (f.val.val a) * g.val.val (a * x) ∂m := by
  let E := (j).toHomeomorph.toMeasurableEquiv
  change (∫ a : Gmodel, star (f.val.val ((j).symm a⁻¹)) * g.val.val ((j).symm (a⁻¹ * j x)) ∂
    (Measure.map (MeasurableEquiv.inv Gmodel) (Measure.map E m))) = _
  rw [integral_map_equiv (MeasurableEquiv.inv Gmodel), integral_map_equiv E]
  simp only [MeasurableEquiv.inv_apply, inv_inv]
  apply integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  change star (f.val.val ((j).symm (j a))) * g.val.val ((j).symm (j a * j x)) = _
  rw [← map_mul, ContinuousMulEquiv.symm_apply_apply, ContinuousMulEquiv.symm_apply_apply]
end Smooth

/-- A scalar is absorbed in the factor at any one infinite place. -/
theorem KPArchPureKernel.smul {g : Test} (hg : KPArchPureKernel g) (c : ℂ) :
    KPArchPureKernel (c • g) := by
  obtain ⟨b,hb⟩ := hg
  let w : I∞ := Classical.arbitrary _
  refine ⟨fun v => (if v = w then c else 1) • b v, fun x => ?_⟩
  change c * g.val.val x = ∏ v, (if v = w then c else 1) * b v ((e) x v)
  rw [hb, Finset.prod_mul_distrib, Fintype.prod_ite_eq' w (fun _ => c)]
  rfl

/-- Separation for the coordinate product measure. -/
theorem kpArchCrossCorrelation_product (μ : ∀ v : I∞, Measure ((D) v))
    [∀ v, (μ v).IsHaarMeasure] {f g : Test} (hf : KPArchPureKernel f) (hg : KPArchPureKernel g) :
    letI := isHaarMeasure_infiniteAdelicProductHaar K n μ
    KPArchPureKernel (kpArchCrossCorrelation (infiniteAdelicProductHaar K n μ) f g) := by
  let := isHaarMeasure_infiniteAdelicProductHaar K n μ
  obtain ⟨b,hb⟩ := hf
  obtain ⟨c,hc⟩ := hg
  refine ⟨fun v => kpCompactCrossCorrelation (μ v) (b v) (c v),fun x => ?_⟩
  rw [kpArchCrossCorrelation_apply]
  refine Eq.trans ?_ (kpArchTensorIntegral μ (fun v a => star (b v a) * c v (a * (e) x v)))
  apply integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  rw [hb, hc]
  change star (∏ v, b v ((e) a v)) * (∏ v, c v ((e) (a * x) v)) = _
  rw [map_mul, star_prod, Finset.prod_mul_distrib]
  rfl

/-- Separability of cross correlations for any Haar normalization. -/
theorem KPArchPureKernel.cross {f g : Test} (hf : KPArchPureKernel f) (hg : KPArchPureKernel g) :
    KPArchPureKernel (kpArchCrossCorrelation m f g) := by
  let μ (v : I∞) : Measure ((D) v) := Measure.haar
  have : ∀ v, (μ v).IsHaarMeasure := fun _ => by unfold μ; infer_instance
  let p := infiniteAdelicProductHaar K n μ
  have : p.IsHaarMeasure := isHaarMeasure_infiniteAdelicProductHaar K n μ
  let c : ℂ := (Measure.haarScalarFactor m p : ℝ)
  have h : kpArchCrossCorrelation m f g = c • kpArchCrossCorrelation p f g := by
    apply Subtype.ext; apply Subtype.ext; funext x
    change _ = c * (kpArchCrossCorrelation p f g).val.val x
    rw [kpArchCrossCorrelation_apply, kpArchCrossCorrelation_apply,
      Measure.isMulLeftInvariant_eq_smul m p, integral_smul_nnreal_measure, NNReal.smul_def,
      Complex.real_smul]
  rw [h]
  exact (kpArchCrossCorrelation_product μ hf hg).smul c

/-- On the diagonal this construction is the usual positive test. -/
theorem kpArchCrossCorrelation_self (f : Test) : kpArchCrossCorrelation m f f = correlation m f := by
  apply Subtype.ext; apply Subtype.ext; funext x
  rw [kpArchCrossCorrelation_apply, correlation_apply]

theorem KPArchPureKernel.correlation {f : Test} (hf : KPArchPureKernel f) :
    KPArchPureKernel (correlation m f) := by
  rw [← kpArchCrossCorrelation_self]
  exact hf.cross m hf

private theorem cross_integrable (f g : Test) (x : G) :
    Integrable (fun a => star (f.val.val a) * g.val.val (a * x)) m := by
  refine ((ArchimedeanGL.continuous K n f.val).star.mul
    ((ArchimedeanGL.continuous K n g.val).comp (continuous_id.mul continuous_const))).integrable_of_hasCompactSupport ?_
  apply HasCompactSupport.of_support_subset_isCompact f.property
  intro a ha
  exact subset_tsupport _ (show f.val.val a ≠ 0 from fun h => ha (by
    change star (f.val.val a) * g.val.val (a * x) = 0
    rw [h, star_zero, zero_mul]))

theorem kpArchCrossCorrelation_add_left (f g k : Test) :
    kpArchCrossCorrelation m (f+g) k = kpArchCrossCorrelation m f k + kpArchCrossCorrelation m g k := by
  apply Subtype.ext; apply Subtype.ext; funext x
  change _ = (kpArchCrossCorrelation m f k).val.val x + (kpArchCrossCorrelation m g k).val.val x
  simp only [kpArchCrossCorrelation_apply]
  change (∫ a, star (f.val.val a + g.val.val a) * k.val.val (a * x) ∂m) = _
  simp only [star_add, add_mul]
  exact integral_add (cross_integrable m f k x) (cross_integrable m g k x)

theorem kpArchCrossCorrelation_add_right (f g k : Test) :
    kpArchCrossCorrelation m f (g+k) = kpArchCrossCorrelation m f g + kpArchCrossCorrelation m f k := by
  apply Subtype.ext; apply Subtype.ext; funext x
  change _ = (kpArchCrossCorrelation m f g).val.val x + (kpArchCrossCorrelation m f k).val.val x
  simp only [kpArchCrossCorrelation_apply]
  change (∫ a, star (f.val.val a) * (g.val.val (a * x) + k.val.val (a * x)) ∂m) = _
  simp only [mul_add]
  exact integral_add (cross_integrable m f g x) (cross_integrable m f k x)

/-- Induction on finite sums, with scalar coefficients included in the factors. -/
theorem kpArchTensorSpace.add_induction {P : Test → Prop} {f : Test}
    (hf : f ∈ kpArchTensorSpace K n) (hp : ∀ g, KPArchPureKernel g → P g)
    (hz : P 0) (ha : ∀ g k, P g → P k → P (g+k)) : P f := by
  suffices h : ∀ c : ℂ, P (c • f) by simpa using h 1
  unfold kpArchTensorSpace at hf
  induction hf using Submodule.span_induction with
  | mem g hg => exact fun c => hp _ (KPArchPureKernel.smul hg c)
  | zero => simpa using hz
  | add g k _ _ hg hk => intro c; rw [smul_add]; exact ha _ _ (hg c) (hk c)
  | smul c g _ hg => intro a; rw [smul_smul]; exact hg _

theorem kpArchTensorSpace.cross_mem {f g : Test} (hf : f ∈ kpArchTensorSpace K n)
    (hg : g ∈ kpArchTensorSpace K n) : kpArchCrossCorrelation m f g ∈ kpArchTensorSpace K n := by
  refine kpArchTensorSpace.add_induction (P := fun h => kpArchCrossCorrelation m h g ∈
    kpArchTensorSpace K n) hf ?_ ?_ ?_
  · intro u hu
    refine kpArchTensorSpace.add_induction (P := fun h => kpArchCrossCorrelation m u h ∈
      kpArchTensorSpace K n) hg (fun v hv => Submodule.subset_span (hu.cross m hv)) ?_ ?_
    ·
      have h : kpArchCrossCorrelation m u 0 = 0 := by
        apply Subtype.ext; apply Subtype.ext; funext x
        rw [kpArchCrossCorrelation_apply]
        change (∫ a, star (u.val.val a) * 0 ∂m) = 0
        simp
      rw [h]; exact Submodule.zero_mem _
    · intro v k hv hk; rw [kpArchCrossCorrelation_add_right]; exact Submodule.add_mem _ hv hk
  ·
    have h : kpArchCrossCorrelation m 0 g = 0 := by
      apply Subtype.ext; apply Subtype.ext; funext x
      rw [kpArchCrossCorrelation_apply]
      change (∫ a, star (0 : ℂ) * g.val.val (a * x) ∂m) = 0
      simp
    rw [h]; exact Submodule.zero_mem _
  · intro v k hv hk; rw [kpArchCrossCorrelation_add_left]; exact Submodule.add_mem _ hv hk

/-- The positive tests obtained from finite tensor sums remain finite tensor sums. -/
theorem kpArchTensorSpace.correlation_mem {f : Test} (hf : f ∈ kpArchTensorSpace K n) :
    correlation m f ∈ kpArchTensorSpace K n := by
  rw [← kpArchCrossCorrelation_self]
  exact kpArchTensorSpace.cross_mem m hf hf

end Langlands.KazhdanPatterson
