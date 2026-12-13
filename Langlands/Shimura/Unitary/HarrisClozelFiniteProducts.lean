import Langlands.Shimura.Unitary.HarrisClozelRegroupTests
import Langlands.Shimura.Unitary.HarrisClozelPrimeProduct
import Langlands.Shimura.Unitary.HarrisClozelTraceFamily

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2400000

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported TensorProduct

namespace Langlands.Shimura.HarrisClozel
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.ClozelRealPlace
open Langlands.Analysis.OperatorIdeals
open scoped CategoryTheory.MonObj

open Langlands.Automorphic.GroupSchemeFunctions Langlands.Shimura.KottwitzLocal
open FiniteUnitary Langlands.Algebra Filter
open scoped Classical
variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

open Langlands.Global.AdelicFunctoriality
open scoped PlaceFactor
set_option hygiene false in
local notation "Gd" => divisionGroup (E := F) (A := A)
set_option hygiene false in
local notation "GQ" => divisionRationalGroup D
set_option hygiene false in
local notation "G₀" => D.rationalUnitaryGroupScheme

variable [FiniteDimensional E A] (q : Global.FinitePlace ℚ)
  {k : ℕ} (σ : Fin k ≃ FinitePlacesAbove E q)
  (mD : ∀ v : Global.FinitePlace E, Measure (v.adicCompletion E ⊗[E] A)ˣ)
  (mU : ∀ v : Global.FinitePlace E, Measure (D.involution.baseChange (v.adicCompletion E)).unitary)
  (φ : ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ)
  (f : ∀ v : Global.FinitePlace E, (D.involution.baseChange (v.adicCompletion E)).unitary → ℂ)

/-- The measure on the rational division group at a finite prime. -/
def finiteDivisionMeasure : Measure (PlaceGroupPoints ℚ GQ (.inr q)) :=
  primeProductMeasure (placeFactorsFinEquiv D q σ) (fun i => mD (σ i).1)

/-- The measure on the rational unitary group at a finite prime. -/
def finiteUnitaryMeasure : Measure (PlaceGroupPoints ℚ G₀ (.inr q)) :=
  primeProductMeasure (placeFactorsUnitaryEquiv D q σ) (fun i => mU (σ i).1)

/-- Combine the unitary factors at all places over a rational prime. -/
def finiteUnitaryProduct : PlaceGroupPoints ℚ G₀ (.inr q) → ℂ :=
  primeProductTest (placeFactorsUnitaryEquiv D q σ) (fun i => f (σ i).1)

/-- Stable matching for the factors above a rational prime, with the division
function specified at the places of the CM field. -/
def IsMatchingAbove : Prop :=
  ∀ (v : FinitePlacesAbove E q) (a : Aˣ) (ha : a ∈ D.involution.unitary) (hr : IsRegular F A a),
    IsPlaceFactorStableMatching D ha hr q v (mD v.1) (mU v.1) (finiteDivisionProduct v.1 φ) (f v.1)

theorem finiteUnitaryProduct_regular (hf : ∀ v : FinitePlacesAbove E q,
    IsLocallyConstant (f v.1) ∧ HasCompactSupport (f v.1)) :
    IsLocallyConstant (finiteUnitaryProduct D q σ f) ∧ HasCompactSupport (finiteUnitaryProduct D q σ f) :=
  primeProductTest_regular (placeFactorsUnitaryEquiv D q σ) _ (fun i => hf (σ i))

variable [∀ v, (mD v).IsHaarMeasure] [∀ v, (mU v).IsHaarMeasure]

/-- The products are Haar and take matching above the prime to matching at it.
The two adelic unimodularity results supply all the factor right invariances. -/
theorem finiteProducts_matching (hG : IsConnectedReductive Gd) (hG₀ : IsConnectedReductive G₀) :
    (finiteDivisionMeasure D q σ mD).IsHaarMeasure ∧ (finiteUnitaryMeasure D q σ mU).IsHaarMeasure ∧
    ∀ (φ : ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ)
      (f : ∀ v : Global.FinitePlace E, (D.involution.baseChange (v.adicCompletion E)).unitary → ℂ),
    IsMatchingAbove D q mD mU φ f →
    IsMatchingAt D (.inr q) (finiteDivisionMeasure D q σ mD) (finiteUnitaryMeasure D q σ mU)
      (fun y => ∏ i, finiteDivisionProduct (σ i).1 φ (placeFactorsFinEquiv D q σ y i))
      (finiteUnitaryProduct D q σ f) := by
  have : (Measure.haar : Measure (AdelicGroupPoints F Gd)).IsMulRightInvariant :=
    adelicHaarUnimodularity.2 F Gd hG
  have : (Measure.haar : Measure (AdelicGroupPoints ℚ GQ)).IsMulRightInvariant :=
    isMulRightInvariant_of_continuousMulEquiv (divisionRationalAdelicEquiv D).symm
      (Measure.haar : Measure (AdelicGroupPoints F Gd)) _
  have : (Measure.haar : Measure (AdelicGroupPoints ℚ G₀)).IsMulRightInvariant :=
    adelicHaarUnimodularity.2 ℚ G₀ hG₀
  obtain ⟨hd, hd'⟩ := primeProductMeasure_haar_rightInvariant (placeFactorsFinEquiv D q σ)
    (fun i => mD (σ i).1)
  obtain ⟨hu, hu'⟩ := primeProductMeasure_haar_rightInvariant (placeFactorsUnitaryEquiv D q σ)
    (fun i => mU (σ i).1)
  refine ⟨hd, hu, ?_⟩
  intro φ f h
  exact isMatchingAt_finite D q σ (fun i => mD (σ i).1) (fun i => mU (σ i).1)
    (fun i => finiteDivisionProduct (σ i).1 φ) (fun i => f (σ i).1) (fun i => h (σ i))

end Langlands.Shimura.HarrisClozel
