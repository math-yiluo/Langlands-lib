import Langlands.Global.GeneralLinearResidualDatumShiftedGram
import Langlands.Global.GeneralLinearResidualDatumWeylParameter
import Langlands.Global.AdelicEisensteinPositiveParametersProof

/-! # Determinant parameters on the Gram contour -/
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

theorem pairing_datumBlockParameter (s : Fin b → ℂ) (g : AdelicGroupPoints F G) :
    complexParameterPairing F P (datumBlockParameter F B s) ((hK).height g) =
      ∑ i, s i * (cuspidalDatumHeight d hd (adelicHomeomorph F N g) i : ℂ) := by
  rw [cuspidalDatumHeight_adelicHomeomorph d hd hK, datumBlockParameter_eq_sum, map_sum,
    LinearMap.sum_apply]
  rfl

theorem datumBlockParameter_injective : Function.Injective (datumBlockParameter F B) := by
  intro u v huv
  funext i
  obtain ⟨x, hx⟩ := surjective_cuspidalDatumHeight (F := F) d hd (Pi.single i 1)
  obtain ⟨g, rfl⟩ := (adelicHomeomorph F N).surjective x
  have h := pairing_datumBlockParameter F a d hd u g
  rw [huv, pairing_datumBlockParameter, hx] at h
  simpa [Pi.single_apply, apply_ite Complex.ofReal] using h.symm

private theorem shifted_dot {m : ℕ} (σ t : X[m]) (x : V[m]) :
    (∑ j, shiftedHeightParameter (WithLp.toLp 2 σ) (WithLp.toLp 2 t) j * (x j : ℂ)) =
      (inner ℝ (WithLp.toLp 2 σ : V[m]) x : ℂ) +
        Complex.I * ((2 * Real.pi * inner ℝ (WithLp.toLp 2 t : V[m]) x : ℝ) : ℂ) := by
  simp only [shiftedHeightParameter, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

namespace DatumGramContour
variable {F a d hd} (C : DatumGramContour F a d hd)

/-- Coefficients of the source spectral point on the block determinant characters. -/
def source (σ t : X[C.m]) : Fin b → ℂ :=
  datumMellinExponent C.H (shiftedHeightParameter (WithLp.toLp 2 σ) (WithLp.toLp 2 t))

theorem source_centred (σ t : X[C.m]) :
    ∑ i, C.source σ t i * (((d i + 1 : ℕ) : ℝ) : ℂ) = 0 :=
  datumMellinExponent_centred d hd C.H (Nat.succ_pos a) C.hi C.liftH _

theorem point_eq (σ t : X[C.m]) : C.point σ t = datumBlockParameter F B (C.source σ t) := by
  have hpair (g : AdelicGroupPoints F G) :
      complexParameterPairing F P (C.point σ t) ((hK).height g) =
        complexParameterPairing F P (datumBlockParameter F B (C.source σ t)) ((hK).height g) := by
    have hl : C.H (cuspidalDatumHeight d hd (adelicHomeomorph F N g)) =
        (hK).mellinHeightCoordinates C.e g := by
      apply C.hi
      rw [← LinearMap.comp_apply, C.liftH, ← C.he]
      rfl
    rw [pairing_datumBlockParameter, source, sum_datumMellinExponent_mul, hl, shifted_dot,
      point, imaginaryParameter_eq_I_smul P, map_add, LinearMap.add_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul, complexParameterPairing_realToComplex,
      complexParameterPairing_realToComplex]
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul,
      realParameterPairing_eq_inner_mellinHeightCoordinates]
  apply (eisensteinPositiveParameters F G P ((fam).M J) ((fam).A J) pJ
    ((fam).l J) ((fam).a J) ((fam).rootPresentation J)).2
  funext x
  have hx := hpair (AdelicGroupPoints.map F P G pJ x.val)
  rw [(hK).height_map] at hx
  exact congrArg Complex.exp hx

private local instance : Mono (CommGroupScheme.groupHom ((fam).f J)).hom.hom.left :=
  ((fam).rootPresentation J).mono_groupHom_f

theorem exists_permutation (i : Fin C.l) :
    ∃ τ : Equiv.Perm (Fin b), (∀ j, d (τ j) = d j) ∧ ∀ σ t : X[C.m],
      weylParameter ((fam).l J) (C.c i) (C.ret i) (C.point σ t) =
        datumBlockParameter F B (C.source σ t ∘ τ) := by
  obtain ⟨f, hf⟩ := C.matching
  obtain ⟨τ, hτ, he⟩ := exists_permutation_weylParameter_datumBlockParameter F B (C.w i)
    ⟨f i, hf i⟩
  refine ⟨τ, fun j => Nat.succ.inj (hτ j), fun σ t => ?_⟩
  rw [C.point_eq]
  exact he _ _ (C.conjugation i) (C.retract i) _

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
