import Langlands.Global.GeneralLinearResidualDatumGramCentre
import Langlands.Global.GeneralLinearResidualDatumGramTarget
import Langlands.Global.GeneralLinearResidualIntervalGramSpan

/-! # The initial Weyl integral in singleton interval coordinates -/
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

/-- Determinant parameters on the affine plane of singleton centres. -/
def datumCentrePoint (u x : DatumCentreSpace d) (i : Fin b) : ℂ :=
  (u.val i : ℂ) + (x.val i : ℂ) * Complex.I

namespace DatumGramContour
variable {F a d hd} (C : DatumGramContour F a d hd)

/-- A size-preserving ordering that realizes the target exponent at every point. -/
def weylOrder (hc : C.HasCorootChart) (i : Fin C.l) : Equiv.Perm (Fin b) :=
  (C.exists_target_permutation hc i).choose

theorem weylOrder_size (hc : C.HasCorootChart) (i : Fin C.l) (j : Fin b) :
    d (C.weylOrder hc i j) = d j := (C.exists_target_permutation hc i).choose_spec.1 j

theorem source_centrePoint (u x : DatumCentreSpace d) :
    C.source (C.centreEquiv.symm u) (C.imaginaryEquiv.symm x) = datumCentrePoint d u x := by
  funext i
  rw [source_eq_centres, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rfl

theorem point_centrePoint (u x : DatumCentreSpace d) :
    C.point (C.centreEquiv.symm u) (C.imaginaryEquiv.symm x) =
      datumBlockParameter F (cuspidalDatumShape d hd) (datumCentrePoint d u x) := by
  rw [C.point_eq, C.source_centrePoint]

theorem target_centrePoint (hc : C.HasCorootChart) (i : Fin C.l) (u x : DatumCentreSpace d) :
    datumMellinExponent C.L (C.target (C.centreEquiv.symm u) (C.imaginaryEquiv.symm x) i) =
      fun j => -conj (datumCentrePoint d u x (C.weylOrder hc i j)) := by
  rw [(C.exists_target_permutation hc i).choose_spec.2, C.source_centrePoint]
  rfl

/-- Kernel for the conjugated pairing, in singleton coordinates. -/
def initialKernel (φ : AdelicGL F N → ℂ) (f : Y → ℂ) (u : DatumCentreSpace d)
    (k : K) (i : Fin C.l) (x : DatumCentreSpace d) : ℂ :=
  conj (C.kernel φ f (C.centreEquiv.symm u) k i (C.imaginaryEquiv.symm x))

/-- The Weyl integrals before moving any real parts. -/
def initialPairing (hc : C.HasCorootChart) (φ : AdelicGL F N → ℂ) (f : Y → ℂ)
    (u : DatumCentreSpace d) (y z : Y) : ℂ :=
  ∫ k, ∑ i, conj (∫ x, C.initialKernel φ f u k i x *
    weylHeightTest (C.weylOrder hc i) y z (datumCentrePoint d u x) ∂Measure.addHaar) ∂dK

theorem pairing_eq_initialPairing (hc : C.HasCorootChart) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (φ : AdelicGL F N → ℂ) (f : Y → ℂ) (u : DatumCentreSpace d),
      C.pairing φ f (C.centreEquiv.symm u) = (c : ℂ) • C.initialPairing hc φ f u := by
  obtain ⟨c, hcpos, h⟩ := C.integral_imaginaryEquiv Measure.addHaar
  refine ⟨c, hcpos, fun φ f u => ?_⟩
  funext y z
  simp only [Pi.smul_apply, smul_eq_mul, pairing, initialPairing, ← integral_const_mul,
    Finset.mul_sum]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun k => Finset.sum_congr rfl fun i _ => ?_
  rw [h, NNReal.smul_def, Complex.real_smul, ← integral_conj]
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only [initialKernel]
  rw [map_mul, starRingEnd_self_apply, weylHeightTest_conj, C.target_centrePoint hc]
  rw [← C.source_centrePoint u x]
  rfl

end DatumGramContour

variable [CompactSpace (AdeleQuotient F)]
variable {S : ∀ i, CuspidalOperatorRealization F (d i)} {φ : AdelicGL F (a + 1) → ℂ}

/-- A single choice of representatives, contour and positive normalization
works simultaneously for all profiles, shifts and regular real parts. -/
theorem exists_initialPairing (hS : ∀ i, IsTrivialOnSplitCentre (S i))
    (hφ : IsCuspidalDatumSection d hd S φ) :
    ∃ (C : DatumGramContour F a d hd) (hc : C.HasCorootChart) (c : ℝ≥0), 0 < c ∧
      ∀ u : DatumCentreSpace d, C.Regular (C.centreEquiv.symm u) →
      ∀ {f : Y → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (y z : Y),
      ⟪projectedDatumPacket F a d hd hS hφ hf hs y,
        projectedDatumPacket F a d hd hS hφ hf hs z⟫_ℂ =
        (c : ℂ) * C.initialPairing hc φ f u y z := by
  obtain ⟨C, hc, hgram⟩ := exists_datumGramContour_coroot F a d hd hS hφ
  obtain ⟨c, hpos, he⟩ := C.pairing_eq_initialPairing hc
  refine ⟨C, hc, c, hpos, fun u hu f hf hs y z => ?_⟩
  rw [hgram _ hu hf hs, he]
  rfl

end Langlands.Global.GeneralLinearResidual
