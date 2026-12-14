import Langlands.Shimura.Unitary.HarrisClozelMatchingFactors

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
namespace Langlands.Shimura.HarrisClozel
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Shimura.AlgebraInvolution
open scoped CategoryTheory.MonObj TensorProduct

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
set_option hygiene false in
local notation "Gd" => divisionGroup (E := F) (A := A)
open Langlands.Global.AdelicFunctoriality Langlands.Shimura.KottwitzLocal Langlands.HarmonicAnalysis
open ClozelPadicPlace FiniteUnitary
open scoped PlaceFactor Langlands.Global.AdelicFunctoriality.FiniteExtension
attribute [local instance] subgroupBorelSpace'

variable [FiniteDimensional E A] [IsCMField F] (v : Global.FinitePlace E)
  (hv : ¬ IsSplitPlace E F v) (hqs : IsQuasiSplitAt D.toSecondKindInvolution n v)

set_option hygiene false in
local notation "GLw" => GeneralLinear n (FiniteCompletion F (placeAbove F v).1)
set_option hygiene false in
local notation "Jv" => quasiSplitInvolution n (nonsplitConj v hv) (nonsplitConj_involutive v hv)
set_option hygiene false in
local notation "eD" => nonsplitPlaceUnitsEquiv D v hv hqs
set_option hygiene false in
local notation "eU" => nonsplitPlaceUnitaryEquiv D v hv hqs

open scoped Classical

/-- Put the matrix test at the unique CM place over `v`, extending by zero elsewhere. -/
def nonsplitDivisionFunctions (b : SchwartzBruhat GLw) :
    ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ :=
  Function.update (fun _ _ => 0) (placeAbove F v).1 (b ∘ nonsplitDivisionChart D v hv hqs)

/-- The unitary test transported from the quasi-split model. -/
def nonsplitUnitaryFunction (g : SchwartzBruhat (Jv).unitary) :
    (D.involution.baseChange (v.adicCompletion E)).unitary → ℂ :=
  g ∘ (eU).symm

theorem nonsplitDivisionFunctions_apply (b : SchwartzBruhat GLw) :
    nonsplitDivisionFunctions D v hv hqs b (placeAbove F v).1 = b ∘ nonsplitDivisionChart D v hv hqs :=
  Function.update_self _ _ _

variable [MeasurableSpace GLw] [BorelSpace GLw]
  (μG : Measure GLw) [μG.IsHaarMeasure] (μU : Measure (Jv).unitary) [μU.IsHaarMeasure]

/-- The image Haar measures work simultaneously for all associated pairs. -/
theorem nonsplit_matching_measures :
    (Measure.map eD μG).IsHaarMeasure ∧ (Measure.map eU μU).IsHaarMeasure ∧
    ∀ (b : SchwartzBruhat GLw) (g : SchwartzBruhat (Jv).unitary),
    ClozelPadicPlace.IsAssociated (Jv) μG μU b g →
    IsMatchingFactor D v (Measure.map eD μG) (Measure.map eU μU)
      (nonsplitDivisionFunctions D v hv hqs b) (nonsplitUnitaryFunction D v hv hqs g) := by
  refine ⟨(eD).isHaarMeasure_map μG, (eU).isHaarMeasure_map μU, ?_⟩
  intro b g hA
  let f : ∀ u : Global.FinitePlace E, (D.involution.baseChange (u.adicCompletion E)).unitary → ℂ :=
    Function.update (fun _ _ => 0) v (nonsplitUnitaryFunction D v hv hqs g)
  have hf : f v = nonsplitUnitaryFunction D v hv hqs g := Function.update_self _ _ _
  have h : IsNonsplitChartPair D v hv hqs (nonsplitDivisionFunctions D v hv hqs b) f b g :=
    ⟨nonsplitDivisionFunctions_apply D v hv hqs b, hf⟩
  rw [← hf]
  exact h.matchingFactor D v hv hqs hA

end Langlands.Shimura.HarrisClozel
