import Langlands.Analysis.Local.QuotientConvolutionKernelProof
import Langlands.Representation.Unitary.IntegratedTranslationPointwiseProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoCanonicalPeriod
import Langlands.TraceFormula.QuotientRightRegular
import Langlands.TraceFormula.TwistedKernelOperator

/-! # Continuous rows for a discrete quotient period -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula
  Langlands.Analysis RankTwoMoments
open scoped CompactlySupported ComplexConjugate
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
    [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure (LeftQuotient Γ))
    (hν : IsCompatible Γ μ Measure.count ν) (f : C_c(G, ℂ))
local notation "X" => LeftQuotient Γ
local notation "H" => Lp ℂ 2 ν
local notation "R" => quotientRightRegular Γ ν hν.right_invariant
local notation "i" => leftQuotientMap Γ

/-- Right convolution with a compactly supported continuous function on the ambient group. -/
def kpQuotientConvolution : H →L[ℂ] H := by
  have := hν.regular
  have := leftQuotient_t2Space Γ Subgroup.isClosed_of_discreteTopology
  have := leftQuotient_locallyCompactSpace Γ
  exact integratedIsometricAction μ R (norm_quotientRightRegular_apply Γ ν hν.right_invariant)
    (aestronglyMeasurable_quotientRightRegular_apply Γ ν hν.right_invariant μ) f
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)

theorem kpQuotientConvolution.apply (v : H) :
    kpQuotientConvolution Γ μ ν hν f v = ∫ a, f a • R a v ∂μ := rfl

/-- The sum on the geometric side represents the continuous diagonal of convolution. -/
theorem kpQuotientConvolution.diagonal :
    HasContinuousDiagonal (kpQuotientConvolution Γ μ ν hν f)
      (twistedKernelDiagonal Γ (MonoidHom.id G) (fun _ h => h) f) := by
  have hΓ : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  have := hν.regular
  have := leftQuotient_t2Space Γ hΓ
  have := leftQuotient_locallyCompactSpace Γ
  have : SecondCountableTopology X := TopologicalSpace.Quotient.secondCountableTopology
    (leftQuotient_isOpenQuotientMap Γ).isOpenMap
  have : SecondCountableTopology Γ := TopologicalSpace.Subtype.secondCountableTopology (Γ : Set G)
  have : Countable Γ := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure Γ) :=
    ⟨fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete⟩
  obtain ⟨k,hk,hpair,_⟩ := quotientConvolutionKernel Γ hΓ Measure.count μ ν hν f
  have hinv (g : Γ) (x : G) : k (g.val * x) = k x := by
    apply ext_inner_right ℂ
    intro v
    rw [(hpair _ v).2, (hpair x v).2]
    congr 1
    funext b
    rw [mul_assoc, show i (g.val * (x * b)) = i (x * b) from
      Quotient.sound (QuotientGroup.rightRel_apply.mpr (by simp [mul_assoc]))]
  refine ⟨descend Γ k hinv, hk.quotient_lift _, fun v => ?_, fun y => ?_⟩
  · have hc : Continuous (fun a : X × G => rightTranslate Γ a.2 a.1) :=
      (continuous_rightTranslate_uncurry Γ).comp continuous_swap
    have hp := integratedTranslationPointwise X ν G μ (fun x a => rightTranslate Γ a x)
      hc.measurable hν.right_invariant R (norm_quotientRightRegular_apply Γ ν hν.right_invariant)
      (aestronglyMeasurable_quotientRightRegular_apply Γ ν hν.right_invariant μ)
      (quotientRightRegular_coeFn Γ ν hν.right_invariant) f
      (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport) v
    refine hp.2.trans (Filter.Eventually.of_forall fun y => ?_)
    obtain ⟨x,rfl⟩ := Quotient.exists_rep y
    exact (hpair x v).2.symm
  obtain ⟨x,rfl⟩ := Quotient.exists_rep y
  let w : C_c(G, ℂ) :=
    { toFun := fun b => star (f (x⁻¹ * b))
      continuous_toFun := (f.continuous.comp (continuous_const.mul continuous_id)).star
      hasCompactSupport' := (f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft x⁻¹)).comp_left
        (star_zero _) }
  obtain ⟨hw,_,u,_,hu,hu'⟩ := quotientL2Unfolding Γ hΓ Measure.count μ ν hν w
  have he : k x = u := by
    apply ext_inner_right ℂ
    intro v
    rw [(hpair x v).2, (hu' v).2.2, ← integral_mul_left_eq_self (fun a => star (w a) * v (i a)) x]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun a => ?_
    change _ = star (star (f (x⁻¹ * (x * a)))) * _
    rw [star_star, inv_mul_cancel_left]
  refine ⟨_, hw, show ⇑(k x) =ᵐ[ν] _ from he.symm ▸ hu, ?_⟩
  have he' : quotientAverage Γ Measure.count w (i x) = star (twistedKernel Γ (MonoidHom.id G) f x x) :=
    quotientAverage_count_star_eq Γ (MonoidHom.id G) continuous_id f x x
  rw [twistedKernelDiagonal_mk, starRingEnd_apply]
  exact (congrArg star he' |>.trans (star_star _)).symm

end Langlands.KazhdanPatterson
