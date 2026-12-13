import Langlands.Representation.RealReductive.BifiniteReproduction
import Langlands.Representation.RealReductive.CompactCompressionTrace
import Langlands.Representation.RealReductive.CompactAverageMajorant
import Langlands.Representation.RealReductive.FullSliceCompactAverage
import Langlands.Representation.RealReductive.WeylDiscriminantCompactAverageStatement
import Langlands.Representation.RealReductive.SphericalFunctionProduct

/-! # Bounding a finite-rank averaged trace on the full slice -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.Analysis.OperatorIdeals Langlands.LinearLieGroup
open scoped InnerProductSpace ContDiff Manifold ENNReal
namespace Langlands.RealReductive.CompactCompression

attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) (π : HilbertRepresentation.{v,w} G)
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]

section Trace
variable (P : π.Space →L[ℂ] π.Space) [FiniteDimensional ℂ P.range]

/-- The averaged trace as a function on the ambient group. -/
def traceFunction (g : G) : ℂ := operatorTrace (P.comp (π.action g))

omit [IsTopologicalGroup G] in
private theorem expand_trace (B : π.Space →L[ℂ] π.Space) :
    operatorTrace (P.comp B) = ∑ j, ⟪stdOrthonormalBasis ℂ P.range j,
      P.rangeRestrict (B (stdOrthonormalBasis ℂ P.range j).val)⟫_ℂ := by
  let : CompleteSpace P.range := FiniteDimensional.complete ℂ P.range
  change operatorTrace (P.range.subtypeL.comp (P.rangeRestrict.comp B)) = _
  exact (operatorTrace_finite_compression P.range.subtypeL (P.rangeRestrict.comp B)).2.trans
    (operatorTrace_eq_sum_diagonal (stdOrthonormalBasis ℂ P.range) _)

omit [IsTopologicalGroup G] in
theorem continuous_traceFunction : Continuous (traceFunction π P) := by
  unfold traceFunction
  simp_rw [expand_trace π P]
  apply continuous_finsetSum
  intro j _
  exact continuous_const.inner (P.rangeRestrict.continuous.comp
    (π.continuous_action.comp (continuous_id.prodMk continuous_const)))

/-- Testing the trace equals taking the trace after integration. -/
theorem integral_traceFunction (f : TestFunction R 1) :
    (∫ x : R.zeroGroup, f.val (x : G) * traceFunction π P x ∂μ) =
      operatorTrace (P.comp (integratedOperator π μ f)) := by
  let b := stdOrthonormalBasis ℂ P.range
  let L (j : Fin (Module.finrank ℂ P.range)) := (innerSL ℂ (b j)).comp P.rangeRestrict
  let F (j : Fin (Module.finrank ℂ P.range)) (x : R.zeroGroup) :=
    f.val (x : G) • π.action (x : G) (b j).val
  have hF (j) : Integrable (F j) μ := integrable_testFunction_action π μ f _
  calc
    _ = ∫ x, ∑ j, L j (F j x) ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [traceFunction, expand_trace, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp [L, F, b]
    _ = ∑ j, L j (∫ x, F j x ∂μ) := by
      rw [integral_finsetSum _ (fun j _ => (L j).integrable_comp (hF j))]
      exact Finset.sum_congr rfl fun j _ => (L j).integral_comp_comm (hF j)
    _ = _ := (expand_trace π P (integratedOperator π μ f)).symm
end Trace

omit [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] in
/-- Continuity follows from the polynomial numerator with a nonvanishing denominator. -/
theorem continuous_discriminant : Continuous R.weylDiscriminant := by
  let p := leftDeterminantPolynomial (A := A)
  have he : R.weylDiscriminant = fun g => R.weylDiscriminantNumerator.val (R.toUnits g) /
      p.val (R.toUnits g) ^ Module.finrank ℝ R.lieAlgebra := by
    funext g
    rw [R.weylDiscriminantNumerator_apply, mul_comm, mul_div_cancel_right₀ _
      (pow_ne_zero _ (leftDeterminantPolynomial_ne_zero _))]
  rw [he]
  have hc := Units.continuous_val.comp R.isEmbedding.continuous
  exact ((continuous_of_mem_polynomialFunctions R.weylDiscriminantNumerator.property).comp hc).div
    (((continuous_of_mem_polynomialFunctions p.property).comp hc).pow _)
    (fun g => pow_ne_zero _ (leftDeterminantPolynomial_ne_zero _))

omit [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] in
/-- Cyclically permuting two factors preserves the Weyl discriminant. -/
theorem discriminant_mul_comm (x y : G) :
    R.weylDiscriminant (x * y) = R.weylDiscriminant (y * x) := by
  have he : (R.adjoint x).conj (R.adjoint (y * x)).toLinearMap =
      (R.adjoint (x * y)).toLinearMap := by
    ext z : 1
    simp only [LinearEquiv.conj_apply_apply, map_mul, LinearEquiv.coe_coe, LinearEquiv.mul_apply,
      LinearEquiv.apply_symm_apply]
  unfold RealReductiveGroup.weylDiscriminant RealReductiveGroup.weylDiscriminantCoefficients
  rw [← he, LinearEquiv.charpoly_conj]

open RealReductiveGroup

/-- On the full slice, smooth tests suffice for a pointwise estimate. -/
theorem fullSlice_pointwise (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (T : G → ℂ) (hT : Continuous T) (W : G → ℝ) (hW : Continuous W) (hw : ∀ x, 0 ≤ W x)
    (htest : ∀ f : TestFunction R 1,
      ‖∫ x : R.zeroGroup, f.val (x : G) * T (x : G) ∂μ‖ ≤
        ∫ x : R.zeroGroup, ‖f.val (x : G)‖ * W (x : G) ∂μ) (g : G) : ‖T g‖ ≤ W g := by
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let := R.expChartedSpace
  let := R.lieGroup ∞
  let : T2Space G := R.isEmbedding.t2Space
  let := R.secondCountableTopology
  let := R.locallyCompactSpace
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let e := R.fullSliceEquiv h₀
  let m := μ.map e
  let : m.IsHaarMeasure := e.isHaarMeasure_map μ
  apply pointwise_of_test m T hT W hW hw g
  intro U hU hgu
  obtain ⟨K, hK, hgK, hKU⟩ := exists_compact_subset hU hgu
  obtain ⟨φ, hφ, hpos, hsupp, hval⟩ := exists_contMDiff_support_eq_eq_one_iff
    𝓘(ℝ, R.lieAlgebra) (n := ⊤) (isOpen_interior (s := K)) (isClosed_singleton (x := g))
      (Set.singleton_subset_iff.mpr hgK)
  have hc : HasCompactSupport φ := by
    change IsCompact (closure (Function.support φ))
    rw [hsupp]
    exact hK.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hK.isClosed)
  have hp (x : G) : 0 ≤ φ x := (hpos (Set.mem_range_self x)).1
  refine ⟨φ, hφ.continuous, hc, hp, (hval g).mp rfl, by rw [hsupp]; exact interior_subset.trans hKU, ?_⟩
  let f : TestFunction R 1 := ⟨fun x => φ x, (R.mem_testFunction_of_fullSlice h₀ hs).mpr
    ⟨Complex.ofRealCLM.contDiff.contMDiff.comp hφ, hc.comp_left Complex.ofReal_zero⟩⟩
  have he (x : G) : ‖f.val x‖ = φ x := by
    change ‖(φ x : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp x)]
  unfold m
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [hemb.integral_map, hemb.integral_map]
  specialize htest f
  simp_rw [he] at htest
  simp_rw [Complex.real_smul]
  exact htest

local notation "K" => R.maximalCompact

section Estimate
variable [MeasurableSpace G] [BorelSpace G]
private local instance : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isMaximalCompact.1

set_option maxHeartbeats 800000 in
/-- On a full slice a uniform bound for the regular character numerator and an
a.e. bound on the averaged reciprocal control the finite-rank averaged trace. -/
theorem traceFunction_bound (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (a : C(K, ℂ)) (hfin : FiniteDimensional ℂ (average K ν π a).range)
    (Θ : R.zeroGroup → ℂ) (hΘ : IsRegularCharacterFunction π 1 μ Θ)
    (B : ℝ) (hB : 0 < B) (hnum : ∀ x : R.zeroGroup, R.IsRegular (x : G) →
      Real.sqrt |R.weylDiscriminant (x : G)| * ‖Θ x‖ ≤ B)
    (W : G → ℝ) (hW : Continuous W) (hw : ∀ x, 0 ≤ W x)
    (havg : ∀ᵐ x : R.zeroGroup ∂μ, (∫⁻ k : K,
      reciprocal (Real.sqrt |R.weylDiscriminant ((x : G) * (k : G))|) ∂ν) ≤
        ENNReal.ofReal (W x)) (g : G) :
    ‖traceFunction π (average K ν π a) g‖ ≤ ‖a‖ * B * W g := by
  let := R.secondCountableTopology
  let := R.locallyCompactSpace
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let : T2Space G := R.isEmbedding.t2Space
  let : LocallyCompactSpace R.zeroGroup := R.isClosed_zeroGroup.locallyCompactSpace
  let j : K → R.zeroGroup := fun k => ⟨k, R.maximalCompact_le_zeroGroup k.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  let D := fun x : R.zeroGroup => Real.sqrt |R.weylDiscriminant (x : G)|
  have hD : Continuous D := ((continuous_discriminant R).comp continuous_subtype_val).abs.sqrt
  have hnum' : ∀ x, D x ≠ 0 → D x * ‖Θ x‖ ≤ B := by
    intro x hx
    exact hnum x (fun he => hx (by simp [D, he]))
  have havg' : ∀ᵐ x : R.zeroGroup ∂μ, (∫⁻ k, reciprocal (D (j k * x)) ∂ν) ≤
      ENNReal.ofReal (W x) := by
    filter_upwards [havg] with x hx
    refine le_trans (le_of_eq ?_) hx
    apply lintegral_congr
    intro k
    change reciprocal (Real.sqrt |R.weylDiscriminant ((k : G) * x)|) = _
    rw [discriminant_mul_comm]
  refine fullSlice_pointwise R μ h₀ hs _ (continuous_traceFunction π _)
    (fun x => ‖a‖ * B * W x) (continuous_const.mul hW)
    (fun x => mul_nonneg (by positivity) (hw x)) ?_ g
  intro f
  let F := R.fullSliceLeftAverage ν h₀ hs f a
  have ht := ((hasTraceOn_iff_integratedOperator π μ F _).mp (hΘ.2.2 F.val F.property)).2
  rw [integral_traceFunction]
  have he : (average K ν π a).comp (integratedOperator π μ f) = integratedOperator π μ F :=
    (R.integratedOperator_fullSliceLeftAverage ν π μ h₀ hs f a).symm
  rw [he, ht]
  have hf : Continuous (fun x : R.zeroGroup => f.val (x : G)) := by
    let := moduleNormedRing A
    let := moduleNormedAlgebra A
    let := R.expChartedSpace
    exact ((mem_testFunction R).mp f.property).1.continuous.comp continuous_subtype_val
  have hi : Integrable (fun x : R.zeroGroup => ‖f.val (x : G)‖ * W x) μ :=
    (hf.norm.mul (hW.comp continuous_subtype_val)).integrable_of_hasCompactSupport
      (((mem_testFunction R).mp f.property).2.1.norm.mul_right)
  let : SecondCountableTopology R.zeroGroup := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SigmaCompactSpace R.zeroGroup := inferInstance
  let : SigmaFinite μ := inferInstance
  let : MeasurableMul₂ R.zeroGroup := ⟨continuous_mul.measurable⟩
  let : MeasurableInv R.zeroGroup := ⟨continuous_inv.measurable⟩
  have hi' := test_average_le μ ν j hj.measurable a ‖a‖ (norm_nonneg _) a.norm_coe_le_norm D
    hD.measurable (fun _ => Real.sqrt_nonneg _) Θ B hB hnum' (fun x => W x)
    (fun x => hw x) havg' (fun x => f.val x) hf.measurable hi
  rw [← integral_const_mul] at hi'
  simp_rw [mul_left_comm _ (‖a‖ * B)]
  exact hi'
end Estimate

end Langlands.RealReductive.CompactCompression
