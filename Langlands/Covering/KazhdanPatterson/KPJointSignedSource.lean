import Langlands.Covering.KazhdanPatterson.KPArchSignedTransfer
import Langlands.Covering.KazhdanPatterson.KPJointArchAverage
import Langlands.Representation.CompactCoefficient.SemisimplicityProof

/-! # Decomposing the signed source into the two ordinary correlations -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
namespace Langlands.KazhdanPatterson.KPArchRadial
open _root_.MeasureTheory Global Global.ArchimedeanGL TraceFormula.ArchimedeanUnitary KTheory
open scoped Classical ComplexConjugate
open private signed_pairing from Langlands.Covering.KazhdanPatterson.KPArchSignedKernel
variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  (P : ArchimedeanPlaceModel K 𝕜)
  [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]
  [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
local notation "G" => InfiniteAdelicGL K 2
local notation "H" => standardInfiniteCompact K 2
local notation "Test" => SmoothCompactKernel K 2
local notation "L" => fun v : NumberField.InfinitePlace K => GeneralLinear 2 (placeCompletion K (Sum.inr v))

/-- The full compact average of a single correlation in joint completion coordinates. -/
def jointCorrelationSource (φ : Test) (x : ∀ v, (L) v) : ℂ :=
  (kpJointArchTest μ φ).val.val ((jointCoordinates K).symm x)

theorem jointCorrelationSource_spherical (φ : Test) :
    IsJointSphericalTest (jointCorrelationSource μ φ) := fullAverage_spherical _

private theorem separate_fullAverage (f u v : Test) (c : ℂ)
    (h : ∀ b : G → ℂ, Continuous b → (∀ k l : H, ∀ g, b (k.val * g * l.val) = b g) →
      (∫ g, f.val.val g * b g ∂μ) = (∫ g, u.val.val g * b g ∂μ) + c * ∫ g, v.val.val g * b g ∂μ)
    (x : G) : (fullAverage f).val.val x =
      (fullAverage u).val.val x + c * (fullAverage v).val.val x := by
  let D : G → ℂ := fun g => (fullAverage f).val.val g -
    ((fullAverage u).val.val g + c * (fullAverage v).val.val g)
  have hc (a : Test) := ArchimedeanGL.continuous K 2 (fullAverage a).val
  have hD : Continuous D := (hc f).sub ((hc u).add (continuous_const.mul (hc v)))
  have hs : HasCompactSupport D := (fullAverage f).property.sub
    ((fullAverage u).property.add (fullAverage v).property.mul_left)
  let b : G → ℂ := fun g => conj (D g)
  have hb : Continuous b := continuous_star.comp hD
  have hi (k l : H) (g : G) : b (k.val * g * l.val) = b g := by
    simp only [b, D, fullAverage_invariant]
  have hint (a : Test) : Integrable (fun g => (fullAverage a).val.val g * b g) μ :=
    ((hc a).mul hb).integrable_of_hasCompactSupport (fullAverage a).property.mul_right
  apply sub_eq_zero.mp
  refine CompactCoefficientSemisimplicity.eq_zero_of_integral_conj_mul_self μ hD hs ?_ x
  change (∫ g, b g * D g ∂μ) = 0
  simp_rw [show ∀ g, b g * D g = D g * b g from fun _ => mul_comm _ _]
  simp only [D, sub_mul, add_mul, mul_assoc]
  have hiuv : Integrable (fun g => (fullAverage u).val.val g * b g + c * ((fullAverage v).val.val g * b g)) μ :=
    (hint u).add ((hint v).const_mul c)
  rw [integral_sub (hint f) hiuv,
    integral_add (hint u) ((hint v).const_mul _), integral_const_mul,
    integral_fullAverage_mul μ f hb hi, integral_fullAverage_mul μ u hb hi,
    integral_fullAverage_mul μ v hb hi, h b hb hi, sub_self]

/-- The single-place averages disappear in the full two-sided average. -/
theorem signedJointSource_eq (s : KPSplitPair K) :
    let t := s.tests K (factors P)
    signedJointSource P μ s = fun x => jointCorrelationSource μ t.1 x +
      s.coeff * jointCorrelationSource μ t.2 x := by
  intro t
  funext x
  refine separate_fullAverage μ (signedKernel P μ s) (splitCorr P μ s.first s.common)
    (splitCorr P μ s.second s.common) s.coeff ?_ ((jointCoordinates K).symm x)
  intro b hb hi
  have hb' : BiInvariant P b :=
    ⟨hb, fun k l => hi ⟨_,compact_mem P k⟩ ⟨_,compact_mem P l⟩⟩
  rw [signed_pairing P μ s hb, integral_biAverage_mul P μ _ hb', integral_biAverage_mul P μ _ hb']

end Langlands.KazhdanPatterson.KPArchRadial
