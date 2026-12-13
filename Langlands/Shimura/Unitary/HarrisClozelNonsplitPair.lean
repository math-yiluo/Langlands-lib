import Langlands.Shimura.Unitary.HarrisClozelFiniteCoordinates
import Langlands.Shimura.Unitary.HarrisClozelNonsplitPlaceMatching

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

/-- The nonsplit matrix chart on the local division group at the unique CM place. -/
def nonsplitDivisionChart : PlaceGroupPoints F Gd (.inr (placeAbove F v).1) ≃ₜ* GLw :=
  (nonsplitDivisionFactor (A := A) v hv).symm.trans (eD).symm

variable (φ : ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ)
  (f : ∀ u : Global.FinitePlace E, (D.involution.baseChange (u.adicCompletion E)).unitary → ℂ)

/-- The two entries at a nonsplit place are obtained by transport from the matrix models. -/
def IsNonsplitChartPair (ψ : SchwartzBruhat GLw) (g : SchwartzBruhat (Jv).unitary) : Prop :=
  φ (placeAbove F v).1 = ψ ∘ nonsplitDivisionChart D v hv hqs ∧ f v = g ∘ (eU).symm

variable {φ f} {ψ : SchwartzBruhat GLw} {g : SchwartzBruhat (Jv).unitary}

theorem IsNonsplitChartPair.regular (h : IsNonsplitChartPair D v hv hqs φ f ψ g) :
    (IsLocallyConstant (φ (placeAbove F v).1) ∧ HasCompactSupport (φ (placeAbove F v).1)) ∧
    (IsLocallyConstant (f v) ∧ HasCompactSupport (f v)) := by
  rw [h.1, h.2]
  exact ⟨⟨ψ.locallyConstant.comp_continuous (nonsplitDivisionChart D v hv hqs).continuous,
      ψ.hasCompactSupport.comp_homeomorph (nonsplitDivisionChart D v hv hqs).toHomeomorph⟩,
    ⟨g.locallyConstant.comp_continuous (eU).symm.continuous,
      g.hasCompactSupport.comp_homeomorph (eU).symm.toHomeomorph⟩⟩

theorem IsNonsplitChartPair.product (h : IsNonsplitChartPair D v hv hqs φ f ψ g) :
    finiteDivisionProduct v φ = ψ ∘ (eD).symm := by
  funext y
  rw [finiteDivisionProduct_nonsplit v φ hv, h.1]
  simp only [Function.comp_apply, nonsplitDivisionChart, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.symm_apply_apply]

variable [MeasurableSpace GLw] [BorelSpace GLw]
  {μG : Measure GLw} [μG.IsHaarMeasure] {μU : Measure (Jv).unitary} [μU.IsHaarMeasure]

/-- Association gives stable matching with the two pushforward measures. -/
theorem IsNonsplitChartPair.matching (h : IsNonsplitChartPair D v hv hqs φ f ψ g)
    (hA : ClozelPadicPlace.IsAssociated (Jv) μG μU ψ g)
    (q : Global.FinitePlace ℚ) (hq : v.asIdeal.LiesOver q.asIdeal)
    {a : Aˣ} (ha : a ∈ D.involution.unitary) (hr : IsRegular F A a) :
    IsPlaceFactorStableMatching D ha hr q ⟨v, hq⟩
      (Measure.map eD μG) (Measure.map eU μU) (finiteDivisionProduct v φ) (f v) := by
  rw [h.product D v hv hqs, h.2]
  intro y₀ hy₀ rD rU gU hgU
  exact isPlaceFactorStableMatching_nonsplit D ha hr q ⟨v, hq⟩ hv hqs hA hy₀ rD rU gU hgU

end Langlands.Shimura.HarrisClozel
