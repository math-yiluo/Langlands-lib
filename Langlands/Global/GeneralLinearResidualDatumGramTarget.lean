import Langlands.Global.GeneralLinearResidualDatumGramParameter

/-! # Target translation exponents on the Gram contour -/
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
local notation "Y" => (Fin b → ℝ)
local notation "X[" m "]" => (Fin m → ℝ)
local notation "V[" m "]" => EuclideanSpace ℝ (Fin m)
local notation "B" => cuspidalDatumShape d hd

open AdelicBlockDeterminantCharacter

omit [NumberField F] in
/-- At a centred determinant parameter the pairing can be computed with
centred block characters, even on an arbitrary height functional. -/
theorem pairing_datumBlockParameter_centred (s : Fin b → ℂ)
    (hs : ∑ j, s j * (((d j + 1 : ℕ) : ℝ) : ℂ) = 0) (v : RealCharacterDual F P) :
    complexParameterPairing F P (datumBlockParameter F B s) v =
      ∑ j : Fin b, s j * (realParameterPairing F P (relativeBlockParameter F B j) v : ℂ) := by
  let x (j : Fin b) := (v (blockCharacter F B j) : ℂ)
  let c : ℂ := (∑ j, x j) / ((N : ℕ) : ℂ)
  have he (j : Fin b) : (realParameterPairing F P (relativeBlockParameter F B j) v : ℂ) =
      x j - (((d j + 1 : ℕ) : ℝ) : ℂ) * c := by
    rw [realParameterPairing_relativeBlockParameter, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.ofReal_sum,
      Complex.ofReal_natCast]
    change x j - ((d j + 1 : ℕ) : ℂ) / ((N : ℕ) : ℂ) * (∑ i, x i) = _
    unfold c
    ring
  simp only [he, mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul, hs,
    zero_mul, sub_zero]
  rw [datumBlockParameter_eq_sum, map_sum, LinearMap.sum_apply]
  rfl

namespace DatumGramContour
variable {F a d hd} (C : DatumGramContour F a d hd)

/-- Expand the lifted target height in the enumerated relative coroots. -/
def corootHeight (y : Y) : RealCharacterDual F P :=
  ∑ j, C.L y j • (fam).relativeCoroot J (C.roots j)

theorem pairing_corootHeight (hc : C.HasCorootChart) (g : AdelicGroupPoints F G)
    (v : RealCharacterParameter F P) (hv : v ∈ relativeParameterSpace (F := F) pJ) :
    realParameterPairing F P v (C.corootHeight (cuspidalDatumHeight d hd (adelicHomeomorph F N g))) =
      realParameterPairing F P v ((hK).height g) := by
  obtain ⟨e', ho, he, hp⟩ := hc
  obtain ⟨u, rfl⟩ := ho v hv
  have hl : C.L (cuspidalDatumHeight d hd (adelicHomeomorph F N g)) =
      (hK).mellinHeightCoordinates e' g := by
    apply C.hj
    rw [← LinearMap.comp_apply, C.liftL, ← hp]
    rfl
  rw [realParameterPairing_eq_inner_mellinHeightCoordinates, corootHeight, hl]
  simp only [map_sum, map_smul, smul_eq_mul, he u, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]

theorem pairing_datumBlockParameter_corootHeight (hc : C.HasCorootChart) (s : Fin b → ℂ)
    (hs : ∑ j, s j * (((d j + 1 : ℕ) : ℝ) : ℂ) = 0) (y : Y) :
    complexParameterPairing F P (datumBlockParameter F B s) (C.corootHeight y) =
      ∑ j, s j * (y j : ℂ) := by
  obtain ⟨x, rfl⟩ := surjective_cuspidalDatumHeight (F := F) d hd y
  obtain ⟨g, rfl⟩ := (adelicHomeomorph F N).surjective x
  rw [← pairing_datumBlockParameter F a d hd s g, pairing_datumBlockParameter_centred F a d hd s hs,
    pairing_datumBlockParameter_centred F a d hd s hs]
  apply Finset.sum_congr rfl
  intro j _
  rw [C.pairing_corootHeight hc g _ (relativeBlockParameter_mem F B j)]

theorem exists_target_permutation (hc : C.HasCorootChart) (i : Fin C.l) :
    ∃ τ : Equiv.Perm (Fin b), (∀ j, d (τ j) = d j) ∧ ∀ σ t : X[C.m],
      datumMellinExponent C.L (C.target σ t i) = fun j => -conj (C.source σ t (τ j)) := by
  obtain ⟨τ, hτ, hw⟩ := C.exists_permutation i
  refine ⟨τ, hτ, fun σ t => ?_⟩
  let s := C.source σ t ∘ τ
  have hs : ∑ j, s j * (((d j + 1 : ℕ) : ℝ) : ℂ) = 0 := by
    rw [← C.source_centred σ t, ← Equiv.sum_comp τ (fun k =>
      C.source σ t k * (((d k + 1 : ℕ) : ℝ) : ℂ))]
    simp only [s, Function.comp_apply, hτ]
  funext j
  have hv := C.pairing_datumBlockParameter_corootHeight hc s hs (Pi.single j 1)
  have eq : complexParameterPairing F P (datumBlockParameter F B s)
      (C.corootHeight (Pi.single j 1)) = s j := by
    simpa [Pi.single_apply, apply_ite Complex.ofReal] using hv
  change datumMellinExponent C.L (C.target σ t i) j = -conj (s j)
  conv_rhs => rw [← eq]
  simp only [datumMellinExponent, target, hw σ t, corootHeight, map_sum, map_smul,
    Complex.real_smul, map_mul, Complex.conj_ofReal, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by unfold s; ring

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
