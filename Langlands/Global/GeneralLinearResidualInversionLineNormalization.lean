import Langlands.Global.GeneralLinearResidualInversionLineTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.RegularNormalizedPresentation

/-! # Growth for normalized archimedean intertwiners along a common inversion line -/
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.ComplexAnalysis BlockShape Set
open scoped Manifold ContDiff Matrix.Norms.Operator NNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem strip_of_norm_re {E : ℂ → ℂ} (hc : Continuous E)
    (h : ∀ z w : ℂ, z.re = w.re → ‖E z‖ = ‖E w‖) : HasStripExponentialGrowth E := by
  intro a b
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b) |>.image
    (hc.norm.comp Complex.continuous_ofReal)).bddAbove
  refine ⟨max C 0, 0, 0, le_max_right _ _, le_rfl, fun z ha hb _ => ?_⟩
  rw [zero_mul, Real.exp_zero, mul_one, h z (z.re : ℂ) (Complex.ofReal_re _).symm]
  exact (hC (mem_image_of_mem _ (show z.re ∈ Icc a b from ⟨ha, hb⟩))).trans (le_max_left _ _)

private theorem strip_prod {ι : Type} (I : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ I, HasStripExponentialGrowth (f i)) :
    HasStripExponentialGrowth (fun z => ∏ i ∈ I, f i z) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using HasStripExponentialGrowth.const 1
  | @insert i I hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F} {a : Fˣ}

/-- The scalar bounds needed to normalize the common inversion line estimate. -/
def HasPairFactorStripBounds (S : ParameterSystem F) (a : Fˣ) : Prop :=
  (∀ xs ys, HasStripExponentialGrowth (S.pairL xs ys).denominator) ∧
  (∀ xs ys z, (∀ x ∈ xs, ∀ y ∈ ys, 0 < z.re + S.exponentRe x + S.exponentRe y) →
      (S.pairL xs ys).denominator z ≠ 0) ∧
  (∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ))) ∧
  (∀ xs ys, HasStripExponentialGrowth (fun z => (S.pairEpsilon xs ys a z : ℂ)))

theorem real_pairFactorStripBounds (a : ℝˣ) : HasPairFactorStripBounds realParameterSystem a := by
  refine ⟨stripGrowth_realPairLFactor_denominator,
    fun xs ys z h => realPairLFactorRightHalfPlaneRegularity xs ys z h,
    realPairEpsilon_differentiable a, fun xs ys => ?_⟩
  apply strip_of_norm_re (realPairEpsilon_differentiable a xs ys).continuous
  intro z w h
  simp only [realParameterSystem, realPairEpsilon, coe_realEpsilon, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr a.ne_zero),
    Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.sub_re, Complex.one_re, h]

theorem complex_pairFactorStripBounds (a : ℂˣ) : HasPairFactorStripBounds complexParameterSystem a := by
  refine ⟨stripGrowth_complexPairLFactor_denominator,
    fun xs ys z h => complexPairLFactorRightHalfPlaneRegularity xs ys z h,
    complexPairEpsilon_differentiable a, fun xs ys => ?_⟩
  apply strip_of_norm_re (complexPairEpsilon_differentiable a xs ys).continuous
  intro z w h
  simp only [complexParameterSystem, complexPairEpsilon, coe_complexEpsilon, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr a.ne_zero),
    Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.mul_im, zero_mul, mul_zero, sub_zero, add_zero,
    Complex.sub_re, Complex.one_re, h]

/-- The inverse normalizing factor is a strip quotient on a common inversion line. -/
theorem HasPairFactorStripBounds.inverseFactor (hb : HasPairFactorStripBounds S a)
    {b : ℕ} {σ : Equiv.Perm (Fin b)} (ds : Fin b → List S.Param)
    {s : ℂ → Fin b → ℂ} (hs : IsCommonInversionLine σ s) (hd : Differentiable ℂ s) :
    HasStripQuotientExtension (fun z => normalizingDenominator S σ ds a (s z) /
      normalizingNumerator S σ ds (s z)) := by
  obtain ⟨hL, hne, hε, hE⟩ := hb
  refine ⟨_, _, (normalizingNumerator_differentiable (S := S) σ ds).comp hd,
    (normalizingDenominator_differentiable σ ds a hε).comp hd, ?_, ?_,
    2 * parameterExponentBound ds, fun z hz => ?_⟩
  · unfold normalizingNumerator
    simp only [Function.comp_def]
    refine strip_prod (permutationInversions b σ) (fun ij z => (S.pairL (ds ij.1) ((ds ij.2).map S.dual)).denominator
      (1 + s z ij.1 - s z ij.2)) ?_
    intro ij hij
    have he (z : ℂ) : 1 + s z ij.1 - s z ij.2 = z + 1 := by
      rw [add_sub_assoc, hs z ij hij, add_comm]
    simp only [he]
    simpa using (hL (ds ij.1) ((ds ij.2).map S.dual)).div_add 1 (c := 1) zero_lt_one
  · unfold normalizingDenominator
    simp only [Function.comp_def]
    refine strip_prod (permutationInversions b σ) (fun ij z => (S.pairL (ds ij.1) ((ds ij.2).map S.dual)).denominator
      (s z ij.1 - s z ij.2) * (S.pairEpsilon (ds ij.1) ((ds ij.2).map S.dual) a
        (s z ij.1 - s z ij.2) : ℂ)) ?_
    intro ij hij
    simp only [fun z => hs z ij hij]
    exact (hL _ _).mul (hE _ _)
  · have hn := normalizingNumerator_ne_zero_of_lt (S := S) hne σ ds (s z)
      (fun ij hij => by rwa [hs z ij hij])
    exact ⟨hn, mul_div_cancel₀ _ hn⟩

variable {N : ℕ} {B : BlockShape N} {π : Blocks F B} {σ : Equiv.Perm (Fin B.length)}
  {ds : Fin B.length → List S.Param}
  {P₀ P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}

/-- The cleared normalization identity on a compact evaluation at a regular point of
the unnormalized presentation. No nonvanishing is needed for the normalized presentation. -/
theorem IsNormalizedPresentationWith.cleared_eval
    (h : IsNormalizedPresentationWith S a σ π ds P₀ P)
    (t : Fin B.length → ℂ) (h₀ : P₀.IsRegularAt t)
    (hn : normalizingNumerator S σ ds t ≠ 0) (f : inducedKFinite π t)
    (k : unitaryCompact F N) (m : (permutedShape B σ).Levi F) :
    P.den t * (normalizingDenominator S σ ds a t / normalizingNumerator S σ ds t *
      compactRestriction ((P₀.value t).val f) k m) = compactRestriction ((P.num t).val f) k m := by
  let E := chartEval k m ∘ₗ compactRestriction (π := permutedBlocks σ π) (s := permutedParameter σ t)
  let L (A : InducedMap π t (permutedBlocks σ π) (permutedParameter σ t)) := E (A.val f)
  have hsmul (b : ℂ) (A : InducedMap π t (permutedBlocks σ π) (permutedParameter σ t)) :
      L (b • A) = b * L A := map_smul E b (A.val f)
  have heq := congrArg L (h.2.2 t)
  rw [hsmul, hsmul] at heq
  change P.den t * (normalizingDenominator S σ ds a t / normalizingNumerator S σ ds t *
    L ((P₀.den t)⁻¹ • P₀.num t)) = L (P.num t)
  rw [hsmul]
  unfold MeromorphicFamily.IsRegularAt at h₀
  field_simp
  linear_combination -heq

/-- The normalized evaluation has right quotient growth on a differentiable common
inversion line, for any section with constant compact restriction. -/
theorem IsNormalizedPresentationWith.inversionLineGrowth
    (h : IsNormalizedPresentationWith S a σ π ds P₀ P)
    (hb : HasPairFactorStripBounds S a) (hg : HasInversionLineGrowth σ π P₀)
    {s : ℂ → Fin B.length → ℂ} (hs : IsCommonInversionLine σ s) (hd : Differentiable ℂ s)
    (u : ∀ z, inducedKFinite π (s z)) (hu : ∀ z, compactRestriction (u z) = compactRestriction (u 0))
    (k : unitaryCompact F N) (m : (permutedShape B σ).Levi F) :
    HasRightQuotientGrowth (fun z => (P.den (s z))⁻¹ *
      compactRestriction ((P.num (s z)).val (u z)) k m) := by
  let f := flatTransport (compactPictureParameterIndependenceFor F) π (s 0) 0 (u 0)
  have hv (z) : flatTransport (compactPictureParameterIndependenceFor F) π 0 (s z) f = u z := by
    apply compactRestriction_injective (π := π) (s z)
    rw [compactRestriction_flatTransport, hu z]
    exact compactRestriction_flatTransport _ _ _ _ _
  have hnum : Differentiable ℂ (fun z => compactRestriction ((P.num (s z)).val (u z)) k m) := by
    have he (z : ℂ) : compactRestriction ((P.num (s z)).val (u z)) =
        P.chartNumerator (s z) (compactRestriction (u 0)) :=
      (P.chart (s z) (u z)).trans (congrArg (P.chartNumerator (s z)) (hu z))
    simp only [he]
    exact (P.chartNumerator_differentiable (compactRestriction (u 0)) k m).comp hd
  obtain ⟨A, hA⟩ := h.2.1.on_inversionLine hs
  refine ((hb.inverseFactor ds hs hd).mul (hg s hs f k m)).growth
    (P.den_differentiable.comp hd) hnum (max A (2 * parameterExponentBound ds)) fun z hz => ?_
  obtain ⟨ha, hbnd⟩ := max_lt_iff.mp hz
  have hn := normalizingNumerator_ne_zero_of_lt (S := S) hb.2.1 σ ds (s z)
    (fun ij hij => by rwa [hs z ij hij])
  simp only [MeromorphicFamily.flatValue, LinearMap.comp_apply, compactRestriction_flatTransport,
    id_eq, hv]
  exact h.cleared_eval _ (hA z ha).1 hn (u z) k m

end Langlands.NormalizedIntertwining.Archimedean
