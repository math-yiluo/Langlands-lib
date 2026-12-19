import Langlands.Covering.KazhdanPatterson.KPJointArchAverage
import Langlands.Covering.KazhdanPatterson.KPTraceLinearPowers
import Langlands.Representation.Archimedean.GardingRiesz

/-! # One-sided smoothing factors for the ordinary spherical correlation -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global Global.ArchimedeanGL TraceFormula.ArchimedeanUnitary
open TraceFormula.RestrictedTensor KPArchRadial
open scoped _root_.InnerProductSpace
variable {K : Type} [Field K] [NumberField K]
local notation "G" => InfiniteAdelicGL K 2
local notation "U" => standardInfiniteCompact K 2
local notation "Test" => SmoothCompactKernel K 2
private local instance : SecondCountableTopology G := infiniteGL_secondCountableTopology K 2
private local instance : LocallyCompactSpace G := by
  have hl (v : NumberField.InfinitePlace K) := (linearPlace_topology v).1
  exact (jointCoordinates K).toHomeomorph.isOpenEmbedding.locallyCompactSpace
open Set Langlands.Archimedean
open scoped Classical Manifold ContDiff _root_.Matrix.Norms.Operator
open private integral_average sfinite_haar from Langlands.Covering.KazhdanPatterson.KPArchBiPairing
open private modelKernel pullKernel adjoint_integral from Langlands.TraceFormula.ArchimedeanCharacterKernels

private local instance : MeasurableSpace U := borel _
private local instance : BorelSpace U := ⟨rfl⟩
variable (K) in
private def compactLaw : Measure U := Measure.haarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩
private local instance : IsProbabilityMeasure (compactLaw K) := ⟨Measure.haarMeasure_self⟩
private local instance : (compactLaw K).IsHaarMeasure := by unfold compactLaw; infer_instance

private def adjointTest (f : Test) : Test := pullKernel (adjointGardingKernel (modelKernel f))

private theorem adjointTest_apply (f : Test) (g : G) :
    (adjointTest f).val.val g = star (f.val.val g⁻¹) := by
  let e := archimedeanGLCoordinates K 2
  change star (f.val.val (e.symm ((e g)⁻¹))) = _
  rw [← map_inv, ContinuousMulEquiv.symm_apply_apply]

private def compactLeft (f : Test) : Test :=
  translatedAverage (compactLaw K) (a := fun k : U => k.val⁻¹) (b := fun _ => 1)
    continuous_subtype_val.inv continuous_const f

private theorem compactLeft_apply (f : Test) (g : G) :
    (compactLeft f).val.val g = ∫ k : U, f.val.val (k.val⁻¹ * g) ∂compactLaw K := by
  change (∫ k : U, f.val.val (k.val⁻¹ * g * 1) ∂compactLaw K) = _
  simp only [mul_one]

private theorem compactLeft_invariant (f : Test) (k : U) (g : G) :
    (compactLeft f).val.val (k.val * g) = (compactLeft f).val.val g := by
  rw [compactLeft_apply, compactLeft_apply,
    ← integral_mul_left_eq_self (μ := compactLaw K) (fun t : U => f.val.val (t.val⁻¹ * (k.val * g))) k]
  simp only [Subgroup.coe_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- The left compact average of the conjugate inverse, a factor of the spherical correlation. -/
def kpJointArchRoot (f : Test) : Test := compactLeft (adjointTest f)

theorem kpJointArchRoot.left (f : Test) (k : U) (g : G) :
    (kpJointArchRoot f).val.val (k.val * g) = (kpJointArchRoot f).val.val g :=
  compactLeft_invariant _ k g

variable [mG : MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (β : Measure (InfiniteAdelicGL K 2)) [β.IsHaarMeasure]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {π : InfiniteAdelicGL K 2 →* (E →L[ℂ] E)} (hπ : IsUnitaryRepresentation π)
local notation "A" => integratedKernel β π hπ
local notation "P" => fixedProjection (π.comp (standardInfiniteCompact K 2).subtype)

private theorem integral_compactLeft (f : Test) {b : G → ℂ} (hb : Continuous b)
    (hi : ∀ k : U, ∀ g, b (k.val * g) = b g) :
    (∫ g, (compactLeft f).val.val g * b g ∂β) = ∫ g, f.val.val g * b g ∂β := by
  have : SFinite β := sfinite_haar β
  simp only [compactLeft_apply]
  refine integral_average β (compactLaw K) (fun k g => k.val⁻¹ * g)
    ((continuous_subtype_val.comp continuous_fst).inv.mul continuous_snd) ?_
    (fun k φ => integral_mul_left_eq_self (μ := β) φ k.val⁻¹)
    (ArchimedeanGL.continuous K 2 f.val) f.property hb (fun k => hi k⁻¹)
  intro S hS
  have hc := isCompact_range (continuous_subtype_val : Continuous (fun k : U => k.val))
  exact ⟨_, hc.mul hS, fun k g hg => ⟨_, mem_range_self k, _, hg, mul_inv_cancel_left _ _⟩⟩

private theorem integrated_compactLeft (f : Test) : A (compactLeft f) = P * A f := by
  let σ := π.comp (standardInfiniteCompact K 2).subtype
  let Q := fixedSubspace σ
  let B := A (compactLeft f)
  let b := (compactLeft f).val.val
  have hB (x : E) : B x = ∫ g, b g • π g x ∂β :=
    integratedKernel_isIntegratedOperator β π hπ (compactLeft f) x
  have hl (x : E) : B x ∈ fixedSubspace σ := by
    intro k
    change π k.val (B x) = B x
    have hi : Integrable (fun g => b g • π g x) β :=
      ((ArchimedeanGL.continuous K 2 (compactLeft f).val).smul
        (hπ.1.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
        (compactLeft f).property.smul_right
    rw [hB, ← (π k.val).integral_comp_comm hi]
    refine Eq.trans ?_ (integral_mul_left_eq_self (μ := β) (fun g => b g • π g x) k.val)
    apply integral_congr_ae
    filter_upwards with g
    have he : b (k.val * g) = b g := compactLeft_invariant f k g
    rw [map_smul, he, map_mul, mul_apply_eq_comp]
  have hp : B = Q.starProjection * B :=
    (ContinuousLinearMap.ext fun x => fixedProjection_eq_self σ (hl x)).symm
  refine hp.trans ?_
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  have ho : Continuous (fun g => π g x) := hπ.1.comp (continuous_id.prodMk continuous_const)
  let w := fun g : G => ⟪Q.starProjection y, π g x⟫_ℂ
  have he (u : Test) : ⟪y,(Q.starProjection * A u) x⟫_ℂ = ∫ g, u.val.val g * w g ∂β := by
    have hu : Integrable (fun g => u.val.val g • π g x) β :=
      ((ArchimedeanGL.continuous K 2 u.val).smul ho).integrable_of_hasCompactSupport u.property.smul_right
    rw [mul_apply_eq_comp, ← Submodule.inner_starProjection_left_eq_right,
      integratedKernel_isIntegratedOperator β π hπ u x, ← integral_inner hu]
    simp only [inner_smul_right, w]
  refine (he (compactLeft f)).trans ((integral_compactLeft β f (continuous_const.inner ho) ?_).trans (he f).symm)
  intro k g
  have h : π k.val (Q.starProjection y) = Q.starProjection y := Q.starProjection_apply_mem y k
  simp only [map_mul, mul_apply_eq_comp]
  simpa only [h] using hπ.2 k.val (Q.starProjection y) (π g x)

private theorem arch_inv : β.IsInvInvariant := by
  have hm : mG = borel G := BorelSpace.measurable_eq
  subst mG
  let : MeasurableSpace G := borel _
  let : BorelSpace G := ⟨rfl⟩
  let δ := leftHaarMeasure K 2
  have : δ.IsInvInvariant := kpTraceLinearHaar_inv (K := K) (r := 1)
  refine ⟨?_⟩
  change Measure.map Inv.inv β = β
  rw [Measure.isMulLeftInvariant_eq_smul β δ, Measure.map_smul _ measurable_inv.aemeasurable,
    Measure.map_inv_eq_self]

private theorem integrated_adjointTest (f : Test) : A (adjointTest f) = (A f).adjoint := by
  have : β.IsInvInvariant := arch_inv β
  apply ContinuousLinearMap.ext
  intro x
  rw [integratedKernel_isIntegratedOperator β π hπ (adjointTest f) x,
    adjoint_integral β hπ (integratedKernel_isIntegratedOperator β π hπ) f x]
  simp only [adjointTest_apply]
  simpa only [inv_inv] using integral_inv_eq_self (fun g => star (f.val.val g) • π g⁻¹ x) β

theorem kpJointArchRoot.square (f : Test) :
    A (kpJointArchTest β f) = A (kpJointArchRoot f) * (A (kpJointArchRoot f)).adjoint := by
  unfold kpJointArchTest kpJointArchRoot
  rw [kpIntegratedKernel_fullAverage β hπ, integrated_compactLeft, integrated_adjointTest,
    integrated_correlation β hπ (integratedKernel_isIntegratedOperator β π hπ)]
  have hs : star P = P := isSelfAdjoint_starProjection _
  change P * (star (A f) * A f) * P = P * star (A f) * star (P * star (A f))
  rw [star_mul, hs, star_star]
  simp only [mul_assoc]

end Langlands.KazhdanPatterson
