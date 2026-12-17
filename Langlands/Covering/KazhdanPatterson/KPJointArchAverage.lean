import Langlands.Covering.KazhdanPatterson.KPJointLinearTail
import Langlands.Covering.KazhdanPatterson.KPArchFullAverage

/-! # The spherical correlation on the infinite factor -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global Global.ArchimedeanGL TraceFormula.ArchimedeanUnitary
open TraceFormula.RestrictedTensor KPArchRadial
open scoped _root_.InnerProductSpace
open private projected_fullAverage from Langlands.Covering.KazhdanPatterson.KPArchFullAverage
variable {K : Type} [Field K] [NumberField K]
local notation "G" => InfiniteAdelicGL K 2
local notation "U" => standardInfiniteCompact K 2
local notation "Test" => SmoothCompactKernel K 2
private local instance : SecondCountableTopology G := infiniteGL_secondCountableTopology K 2
private local instance : LocallyCompactSpace G := by
  have hl (v : NumberField.InfinitePlace K) := (linearPlace_topology v).1
  exact (jointCoordinates K).toHomeomorph.isOpenEmbedding.locallyCompactSpace
variable [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (β : Measure (InfiniteAdelicGL K 2)) [β.IsHaarMeasure]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Bi-averaging a kernel realizes its compression to compact-fixed vectors. -/
theorem kpIntegratedKernel_fullAverage {π : InfiniteAdelicGL K 2 →* (E →L[ℂ] E)}
    (hπ : IsUnitaryRepresentation π) (f : Test) :
    integratedKernel β π hπ (fullAverage f) =
      fixedProjection (π.comp (standardInfiniteCompact K 2).subtype) * integratedKernel β π hπ f *
        fixedProjection (π.comp (standardInfiniteCompact K 2).subtype) := by
  let σ := π.comp (standardInfiniteCompact K 2).subtype
  refine Eq.trans ?_ (projected_fullAverage β hπ (fixedSubspace σ) (fun x k => x.property k) f)
  let B := integratedKernel β π hπ (fullAverage f)
  let b := (fullAverage f).val.val
  have hB (x : E) : B x = ∫ g, b g • π g x ∂β :=
    integratedKernel_isIntegratedOperator β π hπ (fullAverage f) x
  have hl (x : E) : B x ∈ fixedSubspace σ := by
    intro k
    change π k.val (B x) = B x
    have hi : Integrable (fun g => b g • π g x) β :=
      ((ArchimedeanGL.continuous K 2 (fullAverage f).val).smul
        (hπ.1.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
        (fullAverage f).property.smul_right
    rw [hB, ← (π k.val).integral_comp_comm hi]
    refine Eq.trans ?_ (integral_mul_left_eq_self (μ := β) (fun g => b g • π g x) k.val)
    apply integral_congr_ae
    filter_upwards with g
    have he : b (k.val * g) = b g := by simpa using fullAverage_invariant f k 1 g
    rw [map_smul, he, map_mul, mul_apply_eq_comp]
  have hr (k : U) (x : E) : B (σ k x) = B x := by
    let j := (U).subtype
    have hj : Continuous j := continuous_subtype_val
    have he := Langlands.Analysis.NormalizedAverage.map_mul_right_eq_self_of_isCompact β
      j.range (isCompact_range hj) (show j k ∈ j.range from ⟨k,rfl⟩)
    let φ (g : G) := b g • π g x
    have ht : (∫ g, φ (g * j k) ∂β) = ∫ g, φ g ∂β :=
      ((Homeomorph.mulRight (j k)).measurableEmbedding.integral_map φ).symm.trans
        (congrArg (fun m => ∫ g, φ g ∂m) he)
    rw [hB, hB]
    refine Eq.trans ?_ ht
    apply integral_congr_ae
    filter_upwards with g
    have hb : b (g * j k) = b g := by simpa [j] using fullAverage_invariant f 1 k g
    unfold φ
    rw [hb, map_mul, mul_apply_eq_comp]
    rfl
  have ha (x : E) : B.adjoint x ∈ fixedSubspace σ := by
    intro k
    apply ext_inner_right ℂ
    intro y
    have hn : ∀ k x, ‖σ k x‖ = ‖x‖ := fun l =>
      (LinearMap.norm_map_iff_inner_map_map (π l.val)).mpr (hπ.2 l.val)
    rw [inner_act_left hn, ContinuousLinearMap.adjoint_inner_left, hr,
      ContinuousLinearMap.adjoint_inner_left]
  have hc : B * fixedProjection σ = fixedProjection σ * B :=
    comp_starProjection_of_adjoint _ B B.adjoint (fun x y => (B.adjoint_inner_right x y).symm)
      (fun x _ => hl x) (fun x _ => ha x)
  have hp : fixedProjection σ * B = B :=
    ContinuousLinearMap.ext fun x => fixedProjection_eq_self _ (hl x)
  change B = fixedProjection σ * B * fixedProjection σ
  rw [hp, hc, hp]

/-- The ordinary infinite test associated to a smoothing factor. -/
def kpJointArchTest (φ : Test) : Test := fullAverage (correlation β φ)

theorem kpJointArchSquare.integrated [CompactSpace (AdeleQuotient K)] (φ : Test) :
    kpJointArchSquare β φ = integratedKernel β (kpAmbientArchAction K 1)
      (kpAmbientArchAction_unitary K 1) (kpJointArchTest β φ) :=
  (kpIntegratedKernel_fullAverage β (kpAmbientArchAction_unitary K 1) (correlation β φ)).symm

end Langlands.KazhdanPatterson
