import Langlands.Shimura.Unitary.HarrisClozelRealBaseProduct
import Langlands.Shimura.Unitary.HarrisClozelNonsplitFunctions

/-! # Local matching with nonzero twisted trace -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

open NumberField MeasureTheory Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula Langlands.TraceFormula.L2Factorization
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Shimura.HarrisClozel

open Langlands.BaseChange Langlands.HarmonicAnalysis
variable {E F A : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [FiniteDimensional E A]
  [IsTotallyReal E] [IsTotallyComplex F] [Algebra.IsQuadraticExtension E F]
  {r : ℕ} {D : CentralSimpleUnitaryData E F A (r + 1)}
open Langlands.Global.AdelicFunctoriality FiniteUnitary KottwitzLocal
open scoped Classical PlaceFactor
attribute [local instance] placeGroupPoints_totallyDisconnectedSpace

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Ge" => divisionGroup (E := E) (A := A)
open Langlands.JacquetLanglands ClozelPadicPlace Langlands.QuotientIntegration AlgebraInvolution
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension
attribute [local instance] subgroupBorelSpace'

variable [Algebra.IsCentral F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)] [IsCMField F]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (R : RealBaseAction D H) (v : Global.FinitePlace E)

/-- A stable match with its geometric measures and a local representation detecting the
product of the CM tests above this finite place. -/
structure DetectingPair where
  factor : RealBaseFactor R v
  mD : Measure (v.adicCompletion E ⊗[E] A)ˣ
  mU : Measure (D.involution.baseChange (v.adicCompletion E)).unitary
  haarD : mD.IsHaarMeasure
  haarU : mU.IsHaarMeasure
  φ : ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ
  f : (D.involution.baseChange (v.adicCompletion E)).unitary → ℂ
  matching : IsMatchingFactor D v mD mU φ f
  detects : factor.DetectsProduct φ

variable (hv : ¬ IsSplitPlace E F v) (hqs : IsQuasiSplitAt D.toSecondKindInvolution (r + 1) v)

local notation "b" => nonsplitDivisionChart D v hv hqs
local notation "eD" => nonsplitPlaceUnitsEquiv D v hv hqs
local notation "eU" => nonsplitPlaceUnitaryEquiv D v hv hqs
local notation "e" => ContinuousMulEquiv.trans (divisionRealBaseNonsplitChart (A := A) v hv) b
local notation "Jv" => quasiSplitInvolution (r + 1) (nonsplitConj v hv) (nonsplitConj_involutive v hv)
local notation "Fw" => FiniteCompletion F (Subtype.val (placeAbove F v))
local notation "GLw" => GeneralLinear (r + 1) Fw

/-- The composite nonsplit chart intertwines the local action of the global twist with
inverse adjoint for the quasi-split matrix involution. -/
theorem nonsplitDivisionChart_twist (x : PlaceGroupPoints E Ge (.inr v)) :
    e (divisionRealBaseLocalTwist D (.inr v) x) = (Jv).inverseUnits (e x) := by
  have he (y : PlaceGroupPoints E Ge (.inr v)) : eD (e y) =
      FiniteAlgebraUnits.affinePointsContinuousEquiv (R := v.adicCompletion E) (Module.finBasis E A) y := by
    simp only [nonsplitDivisionChart, divisionRealBaseNonsplitChart, ContinuousMulEquiv.trans_apply,
      ContinuousMulEquiv.symm_apply_apply, ContinuousMulEquiv.apply_symm_apply]
    rfl
  apply (eD).injective
  rw [he, show eD ((Jv).inverseUnits (e x)) = placeFactorTwist D v (eD (e x)) from
    nonsplitPlaceUnitsEquiv_twist D v hv hqs _, he]
  exact divisionRealBaseLocalTwist_units D (.inr v) x

variable [CompleteSpace H]

include hv hqs in
/-- Apply twisted trace nonvanishing at an inert or ramified place to a representation
occurring at the unique CM place. -/
theorem RealBaseAction.nonempty_detectingPair_nonsplit
    (hnv : HarrisClozelTwistedTraceNonvanishing)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {τ : Representation ℂ (PlaceGroupPoints F Gd (.inr (placeAbove F v).1)) V}
    (ha : IsAdmissible τ) (hi : τ.IsIrreducible) (ho : R.OccursAt (placeAbove F v).1 τ) :
    Nonempty (DetectingPair R v) := by
  let _ : IsNonarchimedeanLocalField (v.adicCompletion E) := FiniteCompletion.isNonarchimedeanLocalField v
  let _ : IsNonarchimedeanLocalField Fw := FiniteCompletion.isNonarchimedeanLocalField (placeAbove F v).1
  have : FiniteDimensional (v.adicCompletion E) Fw := FiniteExtension.local_finite v (placeAbove F v).1
  have := nonsplitCompletion_isModuleTopology (F := F) v
  have := LocalFieldTopology.generalLinear_t2Space Fw (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fw (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fw (r + 1)
  have := LocalFieldTopology.generalLinear_secondCountableTopology Fw (r + 1)
  let _ : MeasurableSpace GLw := borel _
  have : BorelSpace GLw := ⟨rfl⟩
  let ρ : Representation ℂ GLw V := τ.comp (b).symm.toMulEquiv.toMonoidHom
  have ha' : IsAdmissible ρ := UnitaryOccurrence.isAdmissible_comp (b).symm ha
  have hi' : ρ.IsIrreducible := UnitaryOccurrence.isIrreducible_comp (b).symm.toMulEquiv hi
  have ho' : R.OccursAt (placeAbove F v).1 (ρ.comp (b).toMulEquiv.toMonoidHom) := by
    obtain ⟨j, hj, hj'⟩ := ho
    refine ⟨j, hj, fun g x => ?_⟩
    change j (τ ((b).symm (b g)) x) = _
    rw [ContinuousMulEquiv.symm_apply_apply, hj']
  obtain ⟨M, S, hS, hM⟩ := R.exists_nonsplitFactor v hv b ha' hi' ho'
  let I : ρ.Equiv (ρ.comp (Jv).inverseUnits.toMonoidHom) := .mk S (by
    intro g
    obtain ⟨x, rfl⟩ := (e).surjective g
    apply LinearMap.ext
    intro y
    change S (ρ (e x) y) = ρ ((Jv).inverseUnits (e x)) (S y)
    rw [← nonsplitDivisionChart_twist, hS])
  have hθ : Continuous (Jv).inverseUnits := by
    refine ((eD).symm.continuous.comp ((continuous_placeFactorTwist D v).comp (eD).continuous)).congr ?_
    intro x
    change (eD).symm (placeFactorTwist D v (eD x)) = _
    rw [← nonsplitPlaceUnitsEquiv_twist, ContinuousMulEquiv.symm_apply_apply]
    rfl
  have : LocallyCompactSpace (Jv).unitary :=
    (show IsClosed ((Jv).unitary : Set GLw) from
      isClosed_eq continuous_id hθ).isClosedEmbedding_subtypeVal.locallyCompactSpace
  let mG := (Measure.haar : Measure GLw)
  let mU := (Measure.haar : Measure (Jv).unitary)
  obtain ⟨ψ, g, _, hA, ht⟩ := hnv (v.adicCompletion E) Fw (nonsplitCompletion_finrank v hv)
    (nonsplitConj v hv) (nonsplitConj_involutive v hv) (nonsplitConj_ne_refl v hv)
    (r + 1) V ρ ha' hi' I mG mU
  obtain ⟨hD, hU, hm⟩ := nonsplit_matching_measures D v hv hqs mG mU
  exact ⟨⟨M, _, _, hD, hU, _, _, hm ψ g hA, hM mG ψ ht _
    (nonsplitDivisionFunctions_apply D v hv hqs ψ)⟩⟩

end Langlands.Shimura.HarrisClozel
