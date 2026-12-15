import Langlands.Global.GeneralLinearResidualDatumRightBound

/-! # Absolute convergence of the initial Weyl kernels -/
noncomputable section
open MeasureTheory
open scoped NNReal
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open GeneralLinearGroupPoints
open Langlands.Analysis
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry

variable (F : Type) [Field F] [NumberField F]

attribute [local instance] Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearIsAffine Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearLocallyOfFiniteType
open Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable (a : ℕ)
local notation "G" => groupScheme (Fin (a + 1)) (CommRingCat.of F)
local notation "hGL" => isConnectedReductive_generalLinear F (Fin (a + 1))
local notation "N" => (a + 1)
variable {b : ℕ} (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
open GeneralLinearStandardFamily StandardParabolicFamily PrimitiveAdelicHeight
local notation "fam" => family F N
local notation "J" => blockIndex F N (cuspidalDatumShape d hd)
local notation "P" => StandardParabolicFamily.P (family F N) J
local notation "pJ" => StandardParabolicFamily.p (family F N) J
local notation "hK" => isIwasawaCompact_p F N J

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
open Langlands.Automorphic.GroupSchemeFunctions PositiveRealTorus
open CuspidalPairPoles (IsTrivialOnSplitCentre)
local notation "K" => standardCompactPoints F N
local notation "dK" => compactHaarProbability F G K (IsIwasawaCompact.isCompact hK)
local notation "dG" => normOneRationalQuotientHaarMeasure F G
local notation "Y" => (Fin b → ℝ)
local notation "X[" m "]" => (Fin m → ℝ)
local notation "V[" m "]" => EuclideanSpace ℝ (Fin m)
local notation "B" => cuspidalDatumShape d hd
open AdelicBlockDeterminantCharacter
private local instance : Fintype (relativeWeylGroup (fam).i) :=
  have := ArthurRelative.finite_relativeWeylGroup (fam).connectedReductive (fam).maximalSplit
  Fintype.ofFinite _
private local instance : Mono (CommGroupScheme.groupHom ((fam).f J)).hom.hom.left :=
  ((fam).rootPresentation J).mono_groupHom_f

namespace DatumGramContour
variable {F a d hd} (C : DatumGramContour F a d hd)

theorem target_vertical (σ : X[C.m]) (i : Fin C.l) :
    Continuous (fun t => C.target σ t i) ∧
    ∀ t j, (C.target σ t i j).re = (C.target σ 0 i j).re := by
  obtain ⟨τ, hτ, hw⟩ := C.exists_permutation i
  have hs (t : X[C.m]) : ∑ j, (C.source σ t ∘ τ) j * (((d j + 1 : ℕ) : ℝ) : ℂ) = 0 := by
    rw [← C.source_centred σ t, ← Equiv.sum_comp τ (fun k =>
      C.source σ t k * (((d k + 1 : ℕ) : ℝ) : ℂ))]
    simp only [Function.comp_apply, hτ]
  let r (j : Fin C.m) (k : Fin b) := realParameterPairing F P (relativeBlockParameter F B k)
    ((fam).relativeCoroot J (C.roots j))
  have he (t : X[C.m]) (j : Fin C.m) : C.target σ t i j =
      -conj (∑ k, (((C.centreEquiv σ).val (τ k) : ℂ) +
        ((C.imaginaryEquiv t).val (τ k) : ℂ) * Complex.I) * (r j k : ℂ)) := by
    rw [target, hw, pairing_datumBlockParameter_centred F a d hd _ (hs t)]
    simp only [Function.comp_apply, C.source_eq_centres, r]
  constructor
  · apply continuous_pi
    intro j
    simp_rw [he]
    apply Continuous.neg
    apply Continuous.star
    apply continuous_finsetSum
    intro k _
    exact (continuous_const.add ((Complex.continuous_ofReal.comp
      ((continuous_apply (τ k)).comp (continuous_subtype_val.comp
        C.imaginaryEquiv.toContinuousLinearEquiv.continuous))).mul continuous_const)).mul continuous_const
  · intro t j
    simp [he, Complex.re_sum]

theorem target_laplace_bounds {f : Y → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (σ : X[C.m]) (i : Fin C.l) :
    let g := fun t => compactHeightLaplace (cuspidalDatumMellinProfile C.Ψ f) (C.target σ t i)
    Continuous g ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ t, ‖g t‖ ≤ D := by
  obtain ⟨hf', hs'⟩ := cuspidalDatumMellinProfile_contDiff_hasCompactSupport C.hj hf hs
  obtain ⟨hc, he⟩ := C.target_vertical σ i
  refine ⟨(differentiable_compactHeightLaplace hf'.continuous hs').continuous.comp hc, ?_⟩
  let v : V[C.m] := WithLp.toLp 2 fun j => (C.target σ 0 i j).re
  let y (t : X[C.m]) : V[C.m] := WithLp.toLp 2 fun j => (C.target σ t i j).im / (2 * Real.pi)
  obtain ⟨D, hD, hb⟩ := compactHeightLaplace_uniform_decay hf' hs' (isCompact_singleton (x := v)) 0
  refine ⟨D, hD, fun t => ?_⟩
  have hv : shiftedHeightParameter v (y t) = C.target σ t i := by
    funext j
    change ((C.target σ 0 i j).re : ℂ) +
      ((2 * Real.pi * ((C.target σ t i j).im / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I = _
    rw [mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0), ← he t j, Complex.re_add_im]
  simpa only [pow_zero, one_mul, hv] using hb v (Set.mem_singleton v) (y t)

/-- Factor remaining after extracting the source coefficient in singleton coordinates. -/
def initialMultiplier (φ : AdelicGL F N → ℂ) (f : Y → ℂ) (u : DatumCentreSpace d) (i : Fin C.l)
    (p : K × DatumCentreSpace d) : ℂ :=
  let σ := C.centreEquiv.symm u
  let t := C.imaginaryEquiv.symm p.2
  conj ((C.scale : ℂ) * compactHeightLaplace (cuspidalDatumMellinProfile C.Ψ f) (C.target σ t i)) *
    C.leviFactor φ σ i p.1 t

theorem integrable_source {f : Y → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (σ : X[C.m]) : Integrable (fun x : DatumCentreSpace d => compactHeightSpectralCoefficient
      (cuspidalDatumMellinProfile C.Φ f) σ (C.imaginaryEquiv.symm x)) Measure.addHaar := by
  obtain ⟨hf', hs'⟩ := cuspidalDatumMellinProfile_contDiff_hasCompactSupport C.hi hf hs
  have hi := ((hK).mellinWeightedSection_compactHeight (fun _ => 0) C.e σ hf' hs').1
  let e := C.imaginaryEquiv.symm.toContinuousLinearEquiv
  let ν₀ := Measure.map e Measure.addHaar
  have : ν₀.IsAddHaarMeasure := e.isAddHaarMeasure_map Measure.addHaar
  obtain ⟨c, hν₀⟩ : ∃ c : ℝ≥0, ν₀ = c • (volume : Measure X[C.m]) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  apply (integrable_map_equiv e.toHomeomorph.toMeasurableEquiv
    (compactHeightSpectralCoefficient (cuspidalDatumMellinProfile C.Φ f) σ)).mp
  change Integrable _ ν₀
  rw [hν₀]
  exact hi.smul_measure_nnreal

set_option maxHeartbeats 4000000 in
/-- One threshold for all profiles and all Weyl representatives. -/
theorem exists_integrableInitialKernel [CompactSpace (AdeleQuotient F)]
    {S : ∀ j, CuspidalOperatorRealization F (d j)} {φ : AdelicGL F N → ℂ}
    (hS : ∀ j, IsTrivialOnSplitCentre (S j)) (hφ : IsCuspidalDatumSection d hd S φ) :
    ∃ R : ℝ, ∀ u : DatumCentreSpace d, C.RegularAt R (C.centreEquiv.symm u) →
      C.Regular (C.centreEquiv.symm u) ∧ ∀ {f : Y → ℂ}, ContDiff ℝ (⊤ : ℕ∞) f →
        HasCompactSupport f → C.IntegrableInitialKernel φ f u := by
  obtain ⟨R, hR⟩ := C.exists_leviFactor_bounds hS hφ
  refine ⟨max R C.R, fun u hu => ⟨ParabolicRootPresentation.IsRegularParameter.mono _ _ _
    (le_max_right R C.R) hu, ?_⟩⟩
  intro f hf hs i
  let σ := C.centreEquiv.symm u
  obtain ⟨hc, D, hD, hd₁⟩ := hR σ (ParabolicRootPresentation.IsRegularParameter.mono _ _ _
    (le_max_left R C.R) hu) i
  obtain ⟨hg, T, hT, ht⟩ := C.target_laplace_bounds hf hs σ i
  let : IsProbabilityMeasure dK := compactHaarProbability_isProbabilityMeasure _ _ _ _
  have hi := (C.integrable_source hf hs σ).comp_snd dK
  have hm : AEStronglyMeasurable (C.initialMultiplier φ f u i) ((dK).prod Measure.addHaar) := by
    let : SecondCountableTopology K := inferInstanceAs
      (SecondCountableTopology (K : Set (AdelicGroupPoints F G)))
    have he : Continuous (fun p : K × DatumCentreSpace d => C.imaginaryEquiv.symm p.2) :=
      C.imaginaryEquiv.symm.toContinuousLinearEquiv.continuous.comp continuous_snd
    exact ((continuous_const.mul (hg.comp he)).star.mul
      (hc.comp (continuous_fst.prodMk he))).aestronglyMeasurable
  have hb : ∀ᵐ p ∂(dK).prod (Measure.addHaar : Measure (DatumCentreSpace d)),
      ‖C.initialMultiplier φ f u i p‖ ≤ ‖(C.scale : ℂ)‖ * T * D := by
    filter_upwards with p
    simp only [initialMultiplier, norm_mul, Complex.norm_conj]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (ht _) (norm_nonneg _))
      (hd₁ _ _) (norm_nonneg _) (by positivity)
  refine (hi.mul_bdd hm hb).congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [initialKernel, kernel, initialMultiplier, leviFactor, σ, map_mul, starRingEnd_self_apply]

theorem exists_regularAt (R : ℝ) : ∃ u : DatumCentreSpace d, C.RegularAt R (C.centreEquiv.symm u) := by
  obtain ⟨v, hv, hr⟩ := relativeRegularParameters_nonempty ((fam).rootPresentation J)
    ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1
    (fam).maximalSplit.isSplitSubtorus.1 R
  obtain ⟨σ, rfl⟩ := C.onto v hv
  refine ⟨C.centreEquiv σ, ?_⟩
  rw [LinearEquiv.symm_apply_apply]
  exact hr

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
