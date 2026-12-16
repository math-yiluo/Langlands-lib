import Langlands.Covering.KazhdanPatterson.KPArchJointCoordinates
import Langlands.Covering.KazhdanPatterson.KPArchSignedKernel

/-! # Full compact averaging of archimedean kernels -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open scoped Classical InnerProductSpace
namespace Langlands.KazhdanPatterson.KPArchRadial
open NumberField Global Global.ArchimedeanGL TraceFormula.ArchimedeanUnitary
open _root_.MeasureTheory Set Function
open private integral_average sfinite_haar from Langlands.Covering.KazhdanPatterson.KPArchBiPairing
open private integral_right_image from Langlands.Covering.KazhdanPatterson.KPArchOrbit
variable {K : Type} [Field K] [NumberField K]
local notation "Test" => SmoothCompactKernel K 2
local notation "G" => InfiniteAdelicGL K 2
local notation "H" => standardInfiniteCompact K 2
local notation "X" => (H × H)

private local instance : SecondCountableTopology G := infiniteGL_secondCountableTopology K 2
private local instance : LocallyCompactSpace G := by
  have hl (v : NumberField.InfinitePlace K) := (linearPlace_topology v).1
  exact (jointCoordinates K).toHomeomorph.isOpenEmbedding.locallyCompactSpace
private local instance msPair : MeasurableSpace X := borel _
private local instance bsPair : BorelSpace X := ⟨rfl⟩

variable (K) in
private def pairLaw : Measure X := Measure.haarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩
private local instance : IsProbabilityMeasure (pairLaw K) := ⟨Measure.haarMeasure_self⟩
private local instance : (pairLaw K).IsHaarMeasure := by unfold pairLaw; infer_instance

/-- Smooth compact kernel obtained by averaging against Haar probability on the two
copies of the standard infinite compact subgroup. -/
def fullAverage (f : Test) : Test :=
  translatedAverage (pairLaw K) (a := fun t : X => t.1.val⁻¹) (b := fun t : X => t.2.val)
    (continuous_subtype_val.comp continuous_fst).inv (continuous_subtype_val.comp continuous_snd) f

theorem fullAverage_invariant (f : Test) (k l : H) (g : G) :
    (fullAverage f).val.val (k.val * g * l.val) = (fullAverage f).val.val g := by
  let φ (t : X) := f.val.val (t.1.val⁻¹ * (k.val * g * l.val) * t.2.val)
  refine (integral_mul_left_eq_self (μ := pairLaw K) φ (k,l⁻¹)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with t
  change φ ((k,l⁻¹) * t) = f.val.val (t.1.val⁻¹ * g * t.2.val)
  simp [φ, mul_assoc]

theorem fullAverage_spherical (f : Test) :
    IsJointSphericalTest ((fullAverage f).val.val ∘ (jointCoordinates K).symm) :=
  isJointSphericalTest_of_invariant (ArchimedeanGL.continuous K 2 _) (fullAverage f).property
    (fullAverage_invariant f)

variable [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]

theorem integral_fullAverage_mul (f : Test) {b : G → ℂ} (hb : Continuous b)
    (hi : ∀ k l : H, ∀ g, b (k.val * g * l.val) = b g) :
    (∫ g, (fullAverage f).val.val g * b g ∂μ) = ∫ g, f.val.val g * b g ∂μ := by
  have : SFinite μ := sfinite_haar μ
  let j := (H).subtype
  have hj : Continuous j := continuous_subtype_val
  have hr := isCompact_range hj
  refine integral_average μ (pairLaw K) (fun t g => t.1.val⁻¹ * g * t.2.val)
    (((hj.comp (continuous_fst.comp continuous_fst)).inv.mul continuous_snd).mul
      (hj.comp (continuous_snd.comp continuous_fst))) ?_ ?_
    (ArchimedeanGL.continuous K 2 f.val) f.property hb (fun t => hi t.1⁻¹ t.2)
  · intro S hS
    refine ⟨_, (hr.mul hS).mul hr.inv, fun t g hg => ?_⟩
    exact ⟨_, ⟨_, mem_range_self t.1, _, hg, rfl⟩, _, inv_mem_inv.mpr (mem_range_self t.2),
      by simp [j, mul_assoc]⟩
  · intro t φ
    exact (integral_mul_left_eq_self (μ := μ) (fun g => φ (g * j t.2)) t.1.val⁻¹).trans
      (integral_right_image μ j hj t.2 φ)

private theorem projected_fullAverage {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {π : G →* (E →L[ℂ] E)} (hπ : IsUnitaryRepresentation π)
    (Q : Submodule ℂ E) [CompleteSpace Q] (hQ : ∀ x : Q, ∀ k : H, π k.val x = x)
    (f : Test) :
    Q.starProjection * integratedKernel μ π hπ (fullAverage f) * Q.starProjection =
      Q.starProjection * integratedKernel μ π hπ f * Q.starProjection := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  have hc : Continuous (fun z : G × E => π z.1 z.2) := hπ.1
  have ho : Continuous (fun g : G => π g (Q.starProjection x)) := hc.comp (continuous_id.prodMk continuous_const)
  let b := fun g : G => ⟪Q.starProjection y, π g (Q.starProjection x)⟫_ℂ
  have he (u : Test) : ⟪y,(Q.starProjection * integratedKernel μ π hπ u * Q.starProjection) x⟫_ℂ =
      ∫ g, u.val.val g * b g ∂μ := by
    have hu : Integrable (fun g => u.val.val g • π g (Q.starProjection x)) μ :=
      ((ArchimedeanGL.continuous K 2 u.val).smul ho).integrable_of_hasCompactSupport u.property.smul_right
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ← Submodule.inner_starProjection_left_eq_right,
      integratedKernel_isIntegratedOperator μ π hπ u (Q.starProjection x), ← integral_inner hu]
    simp only [inner_smul_right, b]
  rw [he, he]
  refine integral_fullAverage_mul μ f (continuous_const.inner ho) ?_
  have h (z : E) (k : H) : π k.val (Q.starProjection z) = Q.starProjection z :=
    hQ ⟨_, Q.starProjection_apply_mem z⟩ k
  intro k l g
  simp only [b, map_mul, mul_apply_eq_comp, h]
  simpa only [h] using hπ.2 k.val (Q.starProjection y) (π g (Q.starProjection x))

/-- Full averaging leaves the compressed signed operator unchanged. -/
theorem fullAverage_signed_ambient [CompactSpace (AdeleQuotient K)]
    {𝕜 : Type} [RCLike 𝕜] (P : ArchimedeanPlaceModel K 𝕜)
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
    (V : Finset (Global.FinitePlace K)) (s : KPSplitPair K) :
    let t := s.tests K (factors P)
    let Q := kpAmbientSphericalProjection K 1 V
    let π := kpAmbientArchAction K 1
    kpAmbientArchSquare K 1 V μ t.1 + s.coeff • kpAmbientArchSquare K 1 V μ t.2 =
      Q * integratedKernel μ π (kpAmbientArchAction_unitary K 1) (fullAverage (signedKernel P μ s)) * Q := by
  let Q := kpAmbientSphericalSpace K 1 V
  let : CompleteSpace Q := ambientSphericalComplete K 1 V
  exact (signedKernel_ambient P μ V s).trans
    (projected_fullAverage μ (kpAmbientArchAction_unitary K 1) Q (fun z k => z.property.1 k) _).symm

end Langlands.KazhdanPatterson.KPArchRadial
