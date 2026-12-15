import Langlands.Global.GeneralLinearResidualDatumSourceMatrix

/-! # The Laplace factors in an initial plane coefficient -/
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

namespace DatumGramContour
variable {F a d hd} (C : DatumGramContour F a d hd)

/-- Real matrix of the conjugated target parameter in the source block order. -/
def targetMatrix (i : Fin C.l) (k : Fin b) (j : Fin C.m) : ℝ :=
  -realParameterPairing F P (relativeBlockParameter F B ((C.exists_permutation i).choose.symm k))
    ((fam).relativeCoroot J (C.roots j))

theorem targetMatrix_parameter (i : Fin C.l) (u x : DatumCentreSpace d) :
    blockHeightParameter (C.targetMatrix i) (datumCentrePoint d u x) =
      fun j => conj (C.target (C.centreEquiv.symm u) (C.imaginaryEquiv.symm x) i j) := by
  let τ := (C.exists_permutation i).choose
  have hτ : ∀ j, d (τ j) = d j := (C.exists_permutation i).choose_spec.1
  have hw := (C.exists_permutation i).choose_spec.2
  let σ := C.centreEquiv.symm u
  let t := C.imaginaryEquiv.symm x
  have hs : ∑ j, (C.source σ t ∘ τ) j * (((d j + 1 : ℕ) : ℝ) : ℂ) = 0 := by
    rw [← C.source_centred σ t, ← Equiv.sum_comp τ (fun k =>
      C.source σ t k * (((d k + 1 : ℕ) : ℝ) : ℂ))]
    simp only [Function.comp_apply, hτ]
  funext j
  rw [target, hw, pairing_datumBlockParameter_centred F a d hd _ hs, map_neg, starRingEnd_self_apply]
  unfold blockHeightParameter
  rw [← Equiv.sum_comp τ (fun k => datumCentrePoint d u x k * (C.targetMatrix i k j : ℂ))]
  simp only [targetMatrix, τ, Equiv.symm_apply_apply, Complex.ofReal_neg, mul_neg,
    Finset.sum_neg_distrib, Function.comp_apply, σ, t, C.source_centrePoint]

private theorem conj_laplace {n : ℕ} (f : V[n] → ℂ) (z : Fin n → ℂ) :
    conj (compactHeightLaplace f z) =
      compactHeightLaplace (fun x => conj (f x)) (fun j => conj (z j)) := by
  change conj (∫ x : V[n], Complex.exp (-∑ j, z j * (x j : ℂ)) * f x) =
    ∫ x : V[n], Complex.exp (-∑ j, conj (z j) * (x j : ℂ)) * conj (f x)
  rw [← integral_conj]
  apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [map_mul, ← Complex.exp_conj, map_neg, map_sum, Complex.conj_ofReal]

/-- The profile-dependent factor, entire in the block exponents for smooth
compactly supported profiles. -/
def laplaceWeight (f : Y → ℂ) (i : Fin C.l) (s : Fin b → ℂ) : ℂ :=
  compactHeightLaplace (cuspidalDatumMellinProfile C.Φ f) (blockHeightParameter C.sourceMatrix s) *
    compactHeightLaplace (fun x => conj (cuspidalDatumMellinProfile C.Ψ f x))
      (blockHeightParameter (C.targetMatrix i) s)

/-- Compact average of the unweighted pairing, including the chart scale. -/
def initialLeviAverage (φ : AdelicGL F N → ℂ) (u : DatumCentreSpace d) (i : Fin C.l)
    (x : DatumCentreSpace d) : ℂ :=
  (C.scale : ℂ) * ∫ k, C.leviFactor φ (C.centreEquiv.symm u) i k (C.imaginaryEquiv.symm x) ∂dK

theorem initialKernel_eq (φ : AdelicGL F N → ℂ) (f : Y → ℂ) (u : DatumCentreSpace d)
    (k : K) (i : Fin C.l) (x : DatumCentreSpace d) :
    C.initialKernel φ f u k i x = C.laplaceWeight f i (datumCentrePoint d u x) *
      ((C.scale : ℂ) * C.leviFactor φ (C.centreEquiv.symm u) i k (C.imaginaryEquiv.symm x)) := by
  let σ := C.centreEquiv.symm u
  let t := C.imaginaryEquiv.symm x
  change conj (conj (compactHeightSpectralCoefficient (cuspidalDatumMellinProfile C.Φ f) σ t) *
      (((C.scale : ℂ) * compactHeightLaplace (cuspidalDatumMellinProfile C.Ψ f) (C.target σ t i)) *
        conj (C.leviFactor φ σ i k t))) = _
  simp only [laplaceWeight, C.sourceMatrix_parameter, C.targetMatrix_parameter,
    ← conj_laplace, map_mul, starRingEnd_self_apply, Complex.conj_ofReal,
    compactHeightSpectralCoefficient, σ, t]
  ring

theorem averagedKernel_eq (φ : AdelicGL F N → ℂ) (f : Y → ℂ) (u : DatumCentreSpace d)
    (i : Fin C.l) (x : DatumCentreSpace d) :
    C.averagedKernel φ f u i x = C.laplaceWeight f i (datumCentrePoint d u x) *
      C.initialLeviAverage φ u i x := by
  simp only [averagedKernel, initialLeviAverage, C.initialKernel_eq, integral_const_mul]

theorem initialPlaneKernel_eq (hb : 0 < b) (φ : AdelicGL F N → ℂ) (f : Y → ℂ)
    (u : DatumCentreSpace d) (i : Fin C.l) (v : IntervalCentreEuclideanSpace
      (fun _ : Fin b => 1) (fun j => d j + 1)) :
    C.initialPlaneKernel φ f u i v =
      C.laplaceWeight f i ((datumSingletonChart d hb).planeParameter u v) *
        C.initialLeviAverage φ u i ((datumSingletonEquiv d).symm v) := by
  obtain ⟨x, rfl⟩ := (datumSingletonEquiv d).surjective v
  rw [datumSingletonChart_parameter, initialPlaneKernel, Function.comp_apply,
    LinearEquiv.symm_apply_apply, C.averagedKernel_eq]

theorem conj_profile_smooth {f : (Fin b → ℝ) → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => conj (cuspidalDatumMellinProfile C.Ψ f x)) ∧
    HasCompactSupport (fun x => conj (cuspidalDatumMellinProfile C.Ψ f x)) := by
  obtain ⟨h, h'⟩ := cuspidalDatumMellinProfile_contDiff_hasCompactSupport C.hj hf hs
  refine ⟨Complex.conjCLE.contDiff.comp h, ?_⟩
  have he : Function.support (fun x => conj (cuspidalDatumMellinProfile C.Ψ f x)) =
      Function.support (cuspidalDatumMellinProfile C.Ψ f) := by
    ext x
    simp [Function.mem_support]
  change IsCompact (closure (Function.support _))
  rw [he]
  exact h'

theorem differentiable_laplaceWeight {f : (Fin b → ℝ) → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (i : Fin C.l) : Differentiable ℂ (C.laplaceWeight f i) := by
  obtain ⟨h₁, hs₁⟩ := cuspidalDatumMellinProfile_contDiff_hasCompactSupport C.hi hf hs
  obtain ⟨h₂, hs₂⟩ := C.conj_profile_smooth hf hs
  exact ((differentiable_compactHeightLaplace h₁.continuous hs₁).comp
    (differentiable_blockHeightParameter C.sourceMatrix)).mul
      ((differentiable_compactHeightLaplace h₂.continuous hs₂).comp
        (differentiable_blockHeightParameter (C.targetMatrix i)))

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
