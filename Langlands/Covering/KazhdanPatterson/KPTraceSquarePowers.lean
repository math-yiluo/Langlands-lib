import Langlands.Covering.KazhdanPatterson.KPFixedCentreSourceConvolution
import Langlands.Covering.KazhdanPatterson.KPTraceLinearPowers
import Langlands.Covering.KazhdanPatterson.KPTraceLinearSmooth
import Langlands.TraceFormula.LowerArchimedeanPositivityOperators

/-! # Positive square powers detecting an ordinary source at infinity -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure Global Automorphic
open Langlands.TraceFormula ArchimedeanGL ArchimedeanUnitary KPArchRadial
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Hecke
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open Langlands.Global.ArchimedeanGL
open scoped Classical CompactlySupported ComplexConjugate ContDiff Manifold NNReal
  Matrix.Norms.Operator

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "I" => NumberField.InfinitePlace K
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "G" => InfiniteAdelicGL K (r+1)
local notation "ν" => leftHaarMeasure K (r+1)
private local instance {F : Type} [CommRing F] [TopologicalSpace F] (n : ℕ) :
    MeasurableSpace (GeneralLinear n F) := borel _
private local instance {F : Type} [CommRing F] [TopologicalSpace F] (n : ℕ) :
    BorelSpace (GeneralLinear n F) := ⟨rfl⟩
private local instance squareLocalLC {F : Type} [Field F] (a : NumberField.InfinitePlace F)
    (k : ℕ) : LocallyCompactSpace (GeneralLinear k a.Completion) := by
  let : LocallyCompactSpace (Matrix (Fin k) (Fin k) a.Completion) :=
    inferInstanceAs (LocallyCompactSpace (Fin k → Fin k → a.Completion))
  infer_instance
private local instance squareLocalSC {F : Type} [Field F] (a : NumberField.InfinitePlace F)
    (k : ℕ) : SecondCountableTopology (GeneralLinear k a.Completion) := by
  let : SecondCountableTopology a.Completion := infiniteCompletion_secondCountableTopology F a
  let : SecondCountableTopology (Matrix (Fin k) (Fin k) a.Completion) :=
    inferInstanceAs (SecondCountableTopology (Fin k → Fin k → a.Completion))
  let : SecondCountableTopology (Matrix (Fin k) (Fin k) a.Completion)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology

/-- A smooth local test at an infinite place, read in the coordinate at that place,
is smooth on the infinite adelic group. -/
theorem IsSmoothInfiniteLocalTest.mem_smoothFunctions {n : ℕ} {v : I}
    {b : GeneralLinear n v.Completion → ℂ} (hb : IsSmoothInfiniteLocalTest v b) :
    (fun x : InfiniteAdelicGL K n => b (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v) x)) ∈
      ArchimedeanGL.smoothFunctions K n := by
  change ContMDiff 𝓘(ℝ, ArchimedeanMatrix K n) 𝓘(ℝ, ℂ) ∞
    (fun x : ArchimedeanGL K n => b (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v)
      ((archimedeanGLCoordinates K n).symm x)))
  by_cases hv : v.IsReal
  · have he (x : ArchimedeanGL K n) : Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v)
        ((archimedeanGLCoordinates K n).symm x) =
        Matrix.GeneralLinearGroup.map (ringEquivRealOfIsReal hv).symm.toRingHom
          (realPlaceGLProjection ⟨v, hv⟩ x) :=
      Units.ext (Matrix.ext fun i j => infiniteAdeleCoordinates_symm_real K (x.val i j) v hv)
    simp only [he]
    exact (hb.1 hv).comp (contMDiff_realPlaceGLProjection ⟨v, hv⟩)
  · have hc := not_isReal_iff_isComplex.mp hv
    have he (x : ArchimedeanGL K n) : Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v)
        ((archimedeanGLCoordinates K n).symm x) =
        Matrix.GeneralLinearGroup.map (ringEquivComplexOfIsComplex hc).symm.toRingHom
          (complexPlaceGLProjection ⟨v, hc⟩ x) :=
      Units.ext (Matrix.ext fun i j => infiniteAdeleCoordinates_symm_complex K (x.val i j) v hc)
    simp only [he]
    exact (hb.2 hc).comp (contMDiff_complexPlaceGLProjection ⟨v, hc⟩)

section Local
variable (v : NumberField.InfinitePlace K) (m : Measure (GeneralLinear (r+1) v.Completion)) [m.IsHaarMeasure]
  (b : C_c(GeneralLinear (r+1) v.Completion, ℂ))

/-- The positive local square `b^♯ ⋆ b`, where `b^♯(x) = conj (b x⁻¹)`. -/
def kpLocalSquare : C_c(GeneralLinear (r+1) v.Completion, ℂ) :=
  infiniteCompactConvolution v (r+1) m (infiniteConjInvTest v (r+1) b) b

omit [NumberField K] in
/-- The local square is self-adjoint: `q(x⁻¹) = conj (q x)`. -/
theorem kpLocalSquare_inv (x : GeneralLinear (r+1) v.Completion) :
    kpLocalSquare v m b x⁻¹ = conj (kpLocalSquare v m b x) := by
  simp only [kpLocalSquare, infiniteCompactConvolution_apply, convolutionIntegral,
    infiniteConjInvTest_apply]
  rw [← integral_conj,
    ← integral_mul_left_eq_self (fun y => conj (conj (b y⁻¹) * b (y⁻¹ * x))) x]
  congr 1
  funext y
  simp only [map_mul, Complex.conj_conj, mul_inv_rev, inv_mul_cancel_right]
  ring

/-- The `j`-th positive convolution power of the local square, with `j + 1` factors. -/
def kpLocalSquarePower (j : ℕ) : C_c(GeneralLinear (r+1) v.Completion, ℂ) :=
  infiniteCompactConvolutionPower v (r+1) m (kpLocalSquare v m b) j

variable {v b} in
omit [NumberField K] in
theorem isSmoothInfiniteLocalTest_kpLocalSquare (hb : IsSmoothInfiniteLocalTest v b) :
    IsSmoothInfiniteLocalTest v (kpLocalSquare v m b) :=
  isSmoothInfiniteLocalTest_infiniteCompactConvolution v (r+1) m _ _
    (isSmoothInfiniteLocalTest_conjInv v (r+1) b hb) hb

variable {v b} in
omit [NumberField K] in
theorem isSmoothInfiniteLocalTest_kpLocalSquarePower (hb : IsSmoothInfiniteLocalTest v b)
    (j : ℕ) : IsSmoothInfiniteLocalTest v (kpLocalSquarePower v m b j) :=
  isSmoothInfiniteLocalTest_infiniteCompactConvolutionPower v (r+1) m _
    (isSmoothInfiniteLocalTest_kpLocalSquare m hb) j

omit [NumberField K] in
theorem kpLocalSquarePower_zero : (kpLocalSquarePower v m b 0 : _ → ℂ) = kpLocalSquare v m b :=
  positiveConvolutionPower_zero m _

omit [NumberField K] in
theorem kpLocalSquarePower_succ (j : ℕ) :
    (kpLocalSquarePower v m b (j+1) : _ → ℂ) =
      convolutionIntegral m (kpLocalSquare v m b) (kpLocalSquarePower v m b j) :=
  positiveConvolutionPower_succ m (kpLocalSquare v m b).continuous
    (kpLocalSquare v m b).hasCompactSupport j

end Local

section Global
variable (m : ∀ v : NumberField.InfinitePlace K, Measure (GeneralLinear (r+1) v.Completion)) [∀ v, (m v).IsHaarMeasure]
  (b : ∀ v : NumberField.InfinitePlace K, C_c(GeneralLinear (r+1) v.Completion, ℂ))

/-- Local square powers at the infinite places, and zero at the finite places. -/
def kpSquareFamily (j : ℕ) : ∀ w : V, (L) w → ℂ
  | .inl _ => fun _ => 0
  | .inr v => kpLocalSquarePower v (m v) (b v) j

variable {b} (hb : ∀ v : NumberField.InfinitePlace K, IsSmoothInfiniteLocalTest v (b v))

/-- The tensor of the local square powers as a smooth compact kernel. -/
def kpSquarePowerKernel (j : ℕ) : SmoothCompactKernel K (r+1) :=
  archimedeanSmoothTensor (fun v => kpLocalSquarePower v (m v) (b v) j)
    (fun v => isSmoothInfiniteLocalTest_kpLocalSquarePower (m v) (hb v) j)

theorem kpSquareFamily_realizes (j : ℕ) :
    RealizesKPSourceKernel (kpSquareFamily m b j) (kpSquarePowerKernel m hb j) := by
  intro x
  change _ = ∏ v, kpLocalSquarePower v (m v) (b v) j (infiniteAdelicGLCoordinates K (r+1) x v)
  refine Finset.prod_congr rfl fun v _ => ?_
  exact congrArg (kpLocalSquarePower v (m v) (b v) j) (Units.ext (Matrix.ext fun _ _ => rfl))

include hb in
theorem kpSquareFamily_smooth (j : ℕ) :
    kpTraceLinearArchSmooth (kpSquareFamily m b j) := fun v =>
  IsSmoothInfiniteLocalTest.mem_smoothFunctions
    (isSmoothInfiniteLocalTest_kpLocalSquarePower (m v) (hb v) j)

theorem kpSquareFamily_test (j : ℕ) (v : I) :
    Continuous (kpSquareFamily m b j (.inr v)) ∧ HasCompactSupport (kpSquareFamily m b j (.inr v)) :=
  ⟨(kpLocalSquarePower v (m v) (b v) j).continuous,
    (kpLocalSquarePower v (m v) (b v) j).hasCompactSupport⟩

local notation "δ" => infiniteAdelicProductHaar K (r+1) m

private local instance : SecondCountableTopology G := infiniteGL_secondCountableTopology K (r+1)

private local instance squareProductHaar : Measure.IsHaarMeasure δ :=
  isHaarMeasure_infiniteAdelicProductHaar K (r+1) m

private theorem power_tensor (j : ℕ) :
    positiveConvolutionPower δ (kpSquarePowerKernel m hb 0).val.val j = (kpSquarePowerKernel m hb j).val.val := by
  let q := fun v => kpLocalSquare v (m v) (b v)
  have h0 : (kpSquarePowerKernel m hb 0).val.val = archimedeanTensorTest K (r+1) q := by
    change ⇑(archimedeanTensorTest K (r+1) fun v => kpLocalSquarePower v (m v) (b v) 0) = _
    refine congrArg (fun c => ⇑(archimedeanTensorTest K (r+1) c)) (funext fun v => ?_)
    ext x
    exact congrFun (kpLocalSquarePower_zero v (m v) (b v)) x
  induction j with
  | zero => exact positiveConvolutionPower_zero δ _
  | succ j ih =>
    rw [positiveConvolutionPower_succ δ (ArchimedeanGL.continuous K (r+1) (kpSquarePowerKernel m hb 0).val)
      (kpSquarePowerKernel m hb 0).property j, ih, h0]
    exact convolution_archimedeanTensorTest K (r+1) m q j

omit [NumberField K] in
private theorem convolution_smul (μ : Measure G) (f h : G → ℂ) (a : ℂ) :
    convolutionIntegral μ f (a • h) = a • convolutionIntegral μ f h := by
  funext x
  simp only [convolutionIntegral, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  congr 1
  funext y
  ring

private theorem power_scale (f : G → ℂ) (hc : Continuous f) (hs : HasCompactSupport f) (j : ℕ) :
    positiveConvolutionPower ν f j =
      ((haarScalarFactor ν δ : ℝ) : ℂ) ^ j • positiveConvolutionPower δ f j := by
  have hν : ν = haarScalarFactor ν δ • δ := isMulLeftInvariant_eq_smul ν δ
  induction j with
  | zero => simp only [positiveConvolutionPower_zero, pow_zero, one_smul]
  | succ j ih =>
    rw [positiveConvolutionPower_succ ν hc hs, positiveConvolutionPower_succ δ hc hs, ih,
      convolution_smul, pow_succ, mul_smul]
    congr 1
    funext x
    change (∫ y, f y * positiveConvolutionPower δ f j (y⁻¹ * x) ∂ν) =
      ((haarScalarFactor ν δ : ℝ) : ℂ) • ∫ y, f y * positiveConvolutionPower δ f j (y⁻¹ * x) ∂δ
    conv_lhs => rw [hν]
    rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.coe_smul]

/-- The tensors of the local square powers form a scaled power family for the
Haar measure at infinity. -/
theorem kpSquarePowerKernel_isScaledPowerFamily :
    IsScaledPowerFamily ν (fun j => (kpSquarePowerKernel m hb j).val.val) (haarScalarFactor ν δ) := by
  have hc := ArchimedeanGL.continuous K (r+1) (kpSquarePowerKernel m hb 0).val
  have hs := (kpSquarePowerKernel m hb 0).property
  refine ⟨haarScalarFactor_pos_of_isHaarMeasure ν δ, hc, hs, fun x => ?_, fun j => ?_⟩
  · change (∏ v, kpLocalSquarePower v (m v) (b v) 0 (infiniteAdelicGLCoordinates K (r+1) x⁻¹ v)) =
      conj (∏ v, kpLocalSquarePower v (m v) (b v) 0 (infiniteAdelicGLCoordinates K (r+1) x v))
    rw [map_prod, map_inv]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Pi.inv_apply, kpLocalSquarePower_zero, kpLocalSquare_inv]
  · rw [power_scale m _ hc hs, power_tensor]

omit [NumberField K] in
private theorem integrated_congr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (μ : Measure G) (σ : G →* (H →L[ℂ] H)) (hn : ∀ g x, ‖σ g x‖ = ‖x‖)
    (hm : ∀ x, AEStronglyMeasurable (fun g => σ g x) μ) {f f' : G → ℂ} (h : f = f')
    (hf : Integrable f μ) (hf' : Integrable f' μ) :
    integratedIsometricAction μ σ hn hm f hf = integratedIsometricAction μ σ hn hm f' hf' := by
  subst h
  rfl

private theorem square_ne_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : G →* (H →L[ℂ] H)) (hu : IsIrreducibleUnitaryRepresentation π)
    (T : SmoothCompactKernel K (r+1) → (H →L[ℂ] H)) (hint : ∀ g, IsIntegratedOperator ν π g (T g))
    (B : ∀ v : NumberField.InfinitePlace K, SmoothInfiniteLocalConvolution v (r+1) (m v))
    (g : SmoothCompactKernel K (r+1)) (hg : RealizesKPSourceKernel (kpSourceConvolution B) g)
    (hne : T g ≠ 0) : T (kpSquarePowerKernel m (fun v => (B v).value_smooth) 0) ≠ 0 := by
  let b := fun v => (B v).value
  have hb : ∀ v, IsSmoothInfiniteLocalTest v (b v) := fun v => (B v).value_smooth
  let d := infiniteAdelicProductHaar K (r+1) m
  have : Measure.IsHaarMeasure d := isHaarMeasure_infiniteAdelicProductHaar K (r+1) m
  have hc (x : H) : Continuous fun y => π y x := hu.1.1.comp (continuous_id.prodMk continuous_const)
  have hn (y : G) (x : H) : ‖π y x‖ = ‖x‖ :=
    (LinearMap.norm_map_iff_inner_map_map (π y)).mpr (hu.1.2 y) x
  have hm (x : H) : AEStronglyMeasurable (fun y => π y x) d := (hc x).aestronglyMeasurable
  let c := haarScalarFactor d ν
  have he (g : SmoothCompactKernel K (r+1)) (hg : Integrable g.val.val d) :
      integratedIsometricAction d π hn hm g.val.val hg = (c : ℂ) • T g := by
    ext1 x
    change (∫ y, g.val.val y • π y x ∂d) = (c : ℂ) • T g x
    have hd : d = c • ν := isMulLeftInvariant_eq_smul d ν
    rw [hint g x, hd, integral_smul_nnreal_measure, NNReal.smul_def, Complex.coe_smul]
  have hint (φ : SmoothCompactKernel K (r+1)) : Integrable φ.val.val d :=
    (ArchimedeanGL.continuous K (r+1) φ.val).integrable_of_hasCompactSupport φ.property
  have hgb : (archimedeanTensorTest K (r+1) b : G → ℂ) = g.val.val := by
    funext x
    rw [← hg x]
    change ∏ v, (B v).value (infiniteAdelicGLCoordinates K (r+1) x v) = _
    refine Finset.prod_congr rfl fun v _ => ?_
    exact congrArg (B v).value (Units.ext (Matrix.ext fun _ _ => rfl))
  have hb0 : Integrable (archimedeanTensorTest K (r+1) b : G → ℂ) d := hgb ▸ hint g
  have hT : integratedIsometricAction d π hn hm _ hb0 = (c : ℂ) • T g :=
    (integrated_congr d π hn hm hgb hb0 (hint g)).trans (he g (hint g))
  have hpow : (c : ℂ) • T (kpSquarePowerKernel m hb 0) =
      (star (integratedIsometricAction d π hn hm _ hb0) *
        integratedIsometricAction d π hn hm _ hb0) ^ (0 + 1) :=
    (he _ (hint (kpSquarePowerKernel m hb 0))).symm.trans
      (integratedIsometricAction_archimedeanPositivePower K (r+1) m π hn hm b 0 hb0
        (hint (kpSquarePowerKernel m hb 0)))
  have hc0 : (c : ℂ) ≠ 0 := by
    have := (haarScalarFactor_pos_of_isHaarMeasure d ν).ne'
    exact_mod_cast this
  intro h
  change T (kpSquarePowerKernel m hb 0) = 0 at h
  rw [h, smul_zero, zero_add, pow_one, eq_comm, star_mul_self_eq_zero, hT] at hpow
  exact hne (by rw [← inv_smul_smul₀ hc0 (T g), hpow, smul_zero])

/-- If the tensor of the local tests `b_v` acts nonzero on the infinite factor of the source,
then so does the tensor of the local squares `b_v^♯ ⋆ b_v`: its operator is a positive multiple
of `T^* T`, where `T` is the operator of the tensor of the `b_v`. -/
theorem kpSquarePowerKernel_operator_ne_zero [CompactSpace (AdeleQuotient K)] (S : KPLinearIndex K r)
    (B : ∀ v : NumberField.InfinitePlace K, SmoothInfiniteLocalConvolution v (r+1) (m v))
    (hB : HasKPInfiniteSourceTrace S (kpSourceConvolution B)) :
    kpLinearInfiniteOperator S (kpSquarePowerKernel m (fun v => (B v).value_smooth) 0) ≠ 0 := by
  obtain ⟨g, hg, htr⟩ := hB
  refine square_ne_zero m (kpLinearInfiniteRepresentation S)
    (kpLinearInfiniteRepresentation_irreducible S) (kpLinearInfiniteOperator S)
    (kpLinearInfiniteOperator_integrated S) B g hg fun h => htr ?_
  rw [h, operatorTrace_zero]

/-- For every choice of local Haar measures at infinity, the tensors of the convolution powers
of suitable positive local squares form a scaled power family detecting the source. -/
theorem exists_kpSquarePowers [CompactSpace (AdeleQuotient K)] (S : KPLinearIndex K r) :
    ∃ (b : ∀ v : NumberField.InfinitePlace K, C_c(GeneralLinear (r+1) v.Completion, ℂ))
      (hb : ∀ v, IsSmoothInfiniteLocalTest v (b v)),
      KPTraceLinearPowers S (kpSquarePowerKernel m hb) (haarScalarFactor ν δ) := by
  obtain ⟨B, hB⟩ := HasKPInfiniteSourceTrace.exists_convolutions S m
  exact ⟨_, _, kpSquarePowerKernel_isScaledPowerFamily m _, kpSquarePowerKernel_operator_ne_zero m S B hB⟩

end Global

end Langlands.KazhdanPatterson
