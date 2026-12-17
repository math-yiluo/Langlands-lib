import Langlands.Covering.KazhdanPatterson.KPFixedCentreRadialNeighborhood
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSphericalInfinity
import Langlands.Covering.KazhdanPatterson.KPFixedCentreInfiniteDetection
import Langlands.Covering.KazhdanPatterson.KPArchPowerFactors
import Langlands.TraceFormula.LowerArchimedeanPositivityOperators

/-! # Nonzero ordinary traces of matching complex radial squares -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.KPArchRadial
open _root_.MeasureTheory _root_.MeasureTheory.Measure Global Automorphic NumberField
open Langlands.TraceFormula ArchimedeanGL ArchimedeanUnitary ComplexPlace
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped Classical _root_.InnerProductSpace Matrix.Norms.Operator ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "I" => NumberField.InfinitePlace K
local notation "G" => InfiniteAdelicGL K r
local notation "ν" => leftHaarMeasure K r
local notation "Test" => SmoothCompactKernel K r

private local instance {F : Type} [CommRing F] [TopologicalSpace F] (k : ℕ) :
    MeasurableSpace (GeneralLinear k F) := borel _
private local instance {F : Type} [CommRing F] [TopologicalSpace F] (k : ℕ) :
    BorelSpace (GeneralLinear k F) := ⟨rfl⟩

private theorem haar_inv_invariant (K : Type) [Field K] [NumberField K] (k : ℕ) :
    (leftHaarMeasure K k).IsInvInvariant := by
  have : ∀ v : NumberField.InfinitePlace K, LocallyCompactSpace (GeneralLinear k v.Completion) :=
    fun v => (kpTrace_place_topology K k (.inr v)).2.1
  let m := fun v : NumberField.InfinitePlace K => (haar : Measure (GeneralLinear k v.Completion))
  have : ∀ v, (m v).IsHaarMeasure := fun _ => by unfold m; infer_instance
  let δ := infiniteAdelicProductHaar K k m
  have : δ.IsHaarMeasure := isHaarMeasure_infiniteAdelicProductHaar K k m
  have : δ.IsInvInvariant := isInvInvariant_infiniteAdelicProductHaar K k m
  refine ⟨?_⟩
  change Measure.map Inv.inv (leftHaarMeasure K k) = leftHaarMeasure K k
  rw [isMulLeftInvariant_eq_smul (leftHaarMeasure K k) δ, Measure.map_smul _ measurable_inv.aemeasurable,
    Measure.map_inv_eq_self]

section Spherical
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : InfiniteAdelicGL K r →* (H →L[ℂ] H)) (hu : IsUnitaryRepresentation π)
  (T : SmoothCompactKernel K r → (H →L[ℂ] H)) (hint : ∀ g, IsIntegratedOperator (leftHaarMeasure K r) π g (T g))

include hu hint in
private theorem exists_positive_neighborhood (x : H) (hx : x ≠ 0)
    (hfix : ∀ k : standardInfiniteCompact K r, π k.val x = x) :
    ∃ U : Set G, IsOpen U ∧ (standardInfiniteCompact K r : Set G) ⊆ U ∧
      ∀ g : Test, Function.support g.val.val ⊆ U → 0 < (g.val.val 1).re →
        (∀ y, 0 ≤ (g.val.val y).re ∧ (g.val.val y).im = 0) → T g ≠ 0 := by
  have hc : Continuous (fun y : G => π y x) := hu.1.comp (continuous_id.prodMk continuous_const)
  let L := Complex.reCLM.comp (innerSL ℂ x |>.restrictScalars ℝ)
  have hxx : 0 < L x := by
    change 0 < RCLike.re (inner ℂ x x)
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact pow_pos (norm_pos_iff.mpr hx) 2
  let U := {y : G | 0 < L (π y x)}
  refine ⟨U,isOpen_lt continuous_const (L.continuous.comp hc),?_,?_⟩
  · intro k hk
    change 0 < L (π k x)
    rwa [hfix ⟨k,hk⟩]
  intro g hs h1 hnn
  let f := fun y : G => g.val.val y • π y x
  have hf : Continuous f := (ArchimedeanGL.continuous K r g.val).smul hc
  have hi : Integrable f ν := hf.integrable_of_hasCompactSupport g.property.smul_right
  have he (y : G) : L (f y) = (g.val.val y).re * L (π y x) := by
    have hreal : g.val.val y = ((g.val.val y).re : ℂ) := Complex.ext rfl (hnn y).2
    unfold f
    conv_lhs => rw [hreal,Complex.coe_smul,map_smul,smul_eq_mul]
  have hpos : 0 < ∫ y, L (f y) ∂ν := by
    refine integral_pos_of_integrable_nonneg_nonzero (x := 1) (L.continuous.comp hf)
      (L.integrable_comp hi) (fun y => ?_) ?_
    · change 0 ≤ L (f y)
      rw [he]
      by_cases hy : g.val.val y = 0
      · simp [hy]
      exact mul_nonneg (hnn y).1 (le_of_lt (show 0 < L (π y x) from hs hy))
    · rw [he,map_one,one_apply_eq_self]
      exact (mul_pos h1 hxx).ne'
  intro hz
  apply hpos.ne'
  rw [L.integral_comp_comm hi]
  change L (∫ y, g.val.val y • π y x ∂ν) = 0
  rw [← hint g x,hz,zero_apply,map_zero]

include hu hint in
private theorem trace_square (htc : ∀ g, IsTraceClass (T g)) (g : Test) (hne : T g ≠ 0)
    (a : ℝ) (ha : 0 < a) : operatorTrace (T ((a : ℂ)⁻¹ • correlation ν g)) ≠ 0 := by
  have hsm (c : ℂ) (w : Test) : T (c • w) = c • T w := by
    ext1 y
    rw [hint,_root_.smul_apply,hint]
    change (∫ z, (c * w.val.val z) • π z y ∂ν) = _
    simp only [mul_smul,integral_smul]
  rw [hsm,operatorTrace_smul _ _ (htc _),integrated_correlation ν hu hint]
  apply mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'))
  have h := operatorTrace_star_mul_self_pow_ne_zero (T g) (htc g) hne 0
  rw [zero_add,pow_one] at h
  exact h

variable [IsTotallyComplex K]
  [MeasurableSpace (GeneralLinear r ℂ)] [BorelSpace (GeneralLinear r ℂ)]
  (μ : Measure (GeneralLinear r ℂ)) [IsHaarMeasure μ] (n : ℕ) [NeZero n]

include hu hint in
/-- In a spherical unitary representation with trace-class smoothing, a radial
convolution square from the complex matching family has nonzero trace. -/
theorem exists_archLinearPower_trace (htc : ∀ g, IsTraceClass (T g))
    (hs : HasKPInfiniteSphericalVector π) :
    ∃ (R : I → ℝ) (w : Test), (∀ x, archLinearPower μ n R 1 x = w.val.val x) ∧
      operatorTrace (T w) ≠ 0 := by
  let : SecondCountableTopology G := infiniteGL_secondCountableTopology K r
  let : IsInvInvariant ν := haar_inv_invariant K r
  obtain ⟨x,hx,hfix⟩ := hs
  obtain ⟨U,ho,hU,hne⟩ := exists_positive_neighborhood π hu T hint x hx hfix
  obtain ⟨b,hb,hb'⟩ := exists_archLinearPower_support n μ ν ho hU
  let R := fun _ : I => b
  obtain ⟨a,ha⟩ := archLinearPower_scaled μ n ν
  have hf := ha R
  have hsm : archLinearPower μ n R 0 ∈ smoothFunctions K r :=
    prod_mem_archimedeanSmoothFunctions Finset.univ
      (fun v : I => fun y : G => linearPower (IsTotallyComplex.isComplex v) μ n (R v) 0
        (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v) y))
      (fun v _ => (linearPower_input (IsTotallyComplex.isComplex v) μ n (R v) 0).2.2)
  let g : Test := ⟨⟨_, hsm⟩,hf.2.2.1⟩
  have hg := hne g hb' hb (archLinearPower_nonneg μ n R 0)
  refine ⟨R,(a : ℂ)⁻¹ • correlation ν g,fun y => ?_,trace_square π hu T hint htc g hg a hf.1⟩
  change _ = (a : ℂ)⁻¹ * (correlation ν g).val.val y
  have hapos := Complex.ofReal_ne_zero.mpr hf.1.ne'
  apply mul_left_cancel₀ hapos
  rw [correlation_apply,mul_inv_cancel_left₀ hapos, ← hf.convolution 0 0 y]
  unfold Hecke.convolutionIntegral
  refine Eq.trans ?_ (integral_inv_eq_self (fun z => star (g.val.val z) * g.val.val (z * y)) ν)
  apply integral_congr_ae
  filter_upwards with z
  change _ = conj (archLinearPower μ n R 0 z⁻¹) * _
  rw [hf.2.2.2.1,Complex.conj_conj]
end Spherical

variable [IsTotallyComplex K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
  (μ : Measure (GeneralLinear (r+1) ℂ)) [IsHaarMeasure μ]
attribute [local instance] trivialCoefficientAction

/-- The index one radial tensor realizes a smooth kernel with nonzero trace
on the ordinary infinite factor of `S`. -/
def DetectsKPSourceByRadialSquares (n : ℕ) [NeZero n] (S : KPLinearIndex K r) (R : I → ℝ) : Prop :=
  ∃ w : SmoothCompactKernel K (r+1), (∀ x, archLinearPower μ n R 1 x = w.val.val x) ∧
    operatorTrace (kpLinearInfiniteOperator S w) ≠ 0

/-- A spherical cuspidal source admits detecting radii. -/
theorem exists_detecting_radialSquares (n : ℕ) [NeZero n] (S : KPLinearIndex K r)
    (hs : IsCuspidalRealizationSphericalAtInfinity S.val) :
    ∃ R : I → ℝ, DetectsKPSourceByRadialSquares μ n S R :=
  exists_archLinearPower_trace (kpLinearInfiniteRepresentation S)
    (kpLinearInfiniteRepresentation_irreducible S).1 (kpLinearInfiniteOperator S)
    (kpLinearInfiniteOperator_integrated S) μ n (kpLinearInfiniteOperator_traceClass S)
    (kpLinearInfiniteRepresentation_spherical S hs)

/-- The same radii work for all choices of the finite factors of the pair. -/
theorem exists_archPowerFactors_sourceTrace (S : KPLinearIndex K r)
    (hs : IsCuspidalRealizationSphericalAtInfinity S.val) :
    ∃ R : I → ℝ, ∀ f u, HasArchPowerFactors C μ R 1 f u → HasKPInfiniteSourceTrace S f := by
  obtain ⟨R,w,hw,ht⟩ := exists_detecting_radialSquares μ n S hs
  exact ⟨R, fun _ _ h => ⟨w,fun x => (h.linearTensor x).trans (hw x),ht⟩⟩

end Langlands.KazhdanPatterson.KPArchRadial
