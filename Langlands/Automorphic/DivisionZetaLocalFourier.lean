import Langlands.Automorphic.DivisionOutsideComponentsZetaComparisonStatement
import Langlands.Automorphic.DivisionZetaTraceCoordinates
import Langlands.Global.RankinSelberg.ArchimedeanEqualTestAssembly

/-! # Local simple-algebra Fourier integrals in scalar adelic coordinates -/

noncomputable section

open MeasureTheory
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DivisionZeta

open Langlands.CentralSimple Langlands.Global Langlands.Global.HeckeFunctionalEquation
open Langlands.Global.RankinSelbergGlobal Langlands.Global.RankinSelbergGlobal.EqualSchwartzTensor
open Langlands.HarmonicAnalysis Langlands.Automorphic.DivisionHeckeClass

variable (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]

local notation "d" => Module.finrank F A
local notation "b" => Module.finBasis F A
local notation "P" => FinitePlace F
local notation "B" p:max => FiniteCompletion F p ⊗[F] A

private local instance finiteAlgebraTop (p : P) : TopologicalSpace (B p) :=
  moduleTopology (FiniteCompletion F p) (B p)

private local instance algebraModuleTop (p : P) : IsModuleTopology (FiniteCompletion F p) (B p) :=
  ⟨rfl⟩

private local instance algebraTopRing (p : P) : IsTopologicalRing (B p) :=
  IsModuleTopology.isTopologicalRing (FiniteCompletion F p) (B p)

private local instance finiteAlgebraMeasurable (p : P) : MeasurableSpace (B p) := placeBorel p

private local instance algebraBorelSpace (p : P) : BorelSpace (B p) := ⟨rfl⟩

private abbrev canonicalRowTopology (p : P) : TopologicalSpace (Fin d → FiniteCompletion F p) :=
  @Pi.topologicalSpace (Fin d) (fun _ => FiniteCompletion F p)
    (fun _ => (CompletionPadic.padicField p).canonicalTopologicalData.topology)

/-- Scalar basis coordinates on the local algebra, using the canonical topology on row tests
and the native completion topology on the scalar-extended algebra. -/
def finiteZetaRowChart (p : P) :
    @Homeomorph (B p) (Fin d → FiniteCompletion F p) (finiteAlgebraTop F A p)
      (canonicalRowTopology F A p) := by
  let e := ((b).baseChange (FiniteCompletion F p)).equivFun
  refine @Homeomorph.mk _ _ (finiteAlgebraTop F A p) (canonicalRowTopology F A p)
    e.toEquiv ?_ ?_
  · exact Eq.mp (congrArg (fun t => @Continuous (B p) (Fin d → FiniteCompletion F p)
      (finiteAlgebraTop F A p) t e) (completion_row_topology_eq F d p))
      (IsModuleTopology.continuous_of_linearMap e.toLinearMap)
  · exact Eq.mp (congrArg (fun t => @Continuous (Fin d → FiniteCompletion F p) (B p)
      t (finiteAlgebraTop F A p) e.symm) (completion_row_topology_eq F d p))
      (IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap)

@[simp] theorem finiteZetaRowChart_apply (p : P) (x : B p) :
    finiteZetaRowChart F A p x = ((b).baseChange (FiniteCompletion F p)).equivFun x := rfl

/-- The standard additive character on the native completion. -/
def finiteZetaCharacter (p : P) : UnitaryAdditiveCharacter (FiniteCompletion F p) where
  toAddChar := finiteAdditiveRestriction (standardGlobalAdditiveCharacter F) p
  continuous_toFun := continuous_finiteAdditiveRestriction (standardGlobalAdditiveCharacter F) p
  nontrivial := finiteAdditiveRestriction_standardGlobalAdditiveCharacter_ne_one F p

/-- A compactly supported locally constant test on the local algebra, in scalar coordinates. -/
def finiteZetaRowTest (p : P) (φ : SchwartzBruhat (B p)) : finiteRowTest F d p := by
  letI : TopologicalSpace (FiniteCompletion F p) :=
    (CompletionPadic.padicField p).canonicalTopologicalData.topology
  let e := (finiteZetaRowChart F A p).symm
  exact ⟨φ ∘ e, φ.locallyConstant.comp_continuous e.continuous,
    φ.hasCompactSupport.comp_homeomorph e⟩

/-- Reading a local algebra test in its scalar coordinates preserves its value. -/
theorem finiteZetaRowTest_apply_chart (p : P) (φ : SchwartzBruhat (B p)) (x : B p) :
    finiteZetaRowTest F A p φ (finiteZetaRowChart F A p x) = φ x :=
  congrArg φ (((b).baseChange (FiniteCompletion F p)).equivFun.symm_apply_apply x)

/-- The local additive Haar measure on the algebra is the pullback of the row measure
formed from the self-dual scalar measure for the standard character. -/
def finiteZetaAddHaar (p : P) : Measure (B p) :=
  let K := CompletionPadic.padicField p
  letI : TopologicalSpace (FiniteCompletion F p) := K.canonicalTopologicalData.topology
  letI : MeasurableSpace (FiniteCompletion F p) := borel _
  Measure.map (finiteZetaRowChart F A p).symm
    (rowMeasure (Correspondence.localSelfDualHaar K (standardFiniteAdditiveComponent F p)) d)

/-- The pullback measure is additive Haar for the native module topology. -/
theorem finiteZetaAddHaar_isAddHaar (p : P) :
    IsPlaceAddHaarMeasure p (finiteZetaAddHaar F A p) := by
  let K := CompletionPadic.padicField p
  let D := K.canonicalTopologicalData
  let : TopologicalSpace (FiniteCompletion F p) := D.topology
  let : ValuativeRel (FiniteCompletion F p) := D.valuativeRel
  let : IsNonarchimedeanLocalField (FiniteCompletion F p) := D.localField
  let : T2Space (FiniteCompletion F p) := D.fieldT2
  let : SecondCountableTopology (FiniteCompletion F p) := D.secondCountableTopology
  let : MeasurableSpace (FiniteCompletion F p) := borel _
  let : BorelSpace (FiniteCompletion F p) := ⟨rfl⟩
  let e := (finiteZetaRowChart F A p).symm
  let ν := Correspondence.localSelfDualHaar K (standardFiniteAdditiveComponent F p)
  let μ := rowMeasure ν d
  have : μ.IsAddHaarMeasure := inferInstanceAs (rowMeasure ν d).IsAddHaarMeasure
  exact AddEquiv.isAddHaarMeasure_map μ
    ((b).baseChange (FiniteCompletion F p)).equivFun.symm.toAddEquiv e.continuous e.symm.continuous

variable [Algebra.IsCentral F A] [IsSimpleRing A]

/-- The local row for the reduced-trace Fourier frequency. -/
def localTraceFrequency (p : P) (y : B p) (j : Fin d) : FiniteCompletion F p :=
  extendedReducedTrace F A (FiniteCompletion F p)
    (y * ((1 : FiniteCompletion F p) ⊗ₜ[F] b j))

private theorem localTracePairing_eq_row (p : P) (y x : B p) :
    reducedTraceOf (F := FiniteCompletion F p) (reducedDegree F A) (y * x) =
      ∑ j, finiteZetaRowChart F A p x j * localTraceFrequency F A p y j := by
  let : CharZero (FiniteCompletion F p) := Algebra.charZero_of_charZero F (FiniteCompletion F p)
  rw [← extendedReducedTrace_eq_reducedTraceOf]
  let β := (b).baseChange (FiniteCompletion F p)
  conv_lhs => rw [← β.sum_repr x, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, map_smul]
  change β.repr x j * extendedReducedTrace F A (FiniteCompletion F p) (y * β j) = _
  rw [finiteZetaRowChart_apply, Module.Basis.equivFun_apply, Module.Basis.baseChange_apply]
  rfl

/-- The local simple-algebra Fourier integral agrees with the canonical row Fourier
integral at the reduced-trace frequency. -/
theorem simpleFourier_eq_padicRowFourier (p : P) (φ : SchwartzBruhat (B p)) (y : B p) :
    simpleFourier (finiteZetaCharacter F p) (reducedDegree F A)
      (finiteZetaAddHaar F A p) φ y =
      padicRowFourier (CompletionPadic.padicField p) (standardFiniteAdditiveComponent F p)
        (Correspondence.localSelfDualHaar _ (standardFiniteAdditiveComponent F p))
        d (finiteZetaRowTest F A p φ) (localTraceFrequency F A p y) := by
  let f (z : B p) := φ z * (finiteZetaCharacter F p).complex
    (reducedTraceOf (F := FiniteCompletion F p) (reducedDegree F A) (y * z))
  let K := CompletionPadic.padicField p
  let : TopologicalSpace (FiniteCompletion F p) := K.canonicalTopologicalData.topology
  let : SecondCountableTopology (FiniteCompletion F p) :=
    K.canonicalTopologicalData.secondCountableTopology
  let : MeasurableSpace (FiniteCompletion F p) := borel _
  let : BorelSpace (FiniteCompletion F p) := ⟨rfl⟩
  let e := finiteZetaRowChart F A p
  let μ := rowMeasure (Correspondence.localSelfDualHaar K (standardFiniteAdditiveComponent F p)) d
  change (∫ z, f z ∂Measure.map e.symm μ) = _
  calc
    (∫ z, f z ∂Measure.map e.symm μ) = ∫ x, f (e.symm x) ∂μ :=
      e.symm.measurableEmbedding.integral_map f
    _ = _ := by
      unfold padicRowFourier rowFourierIntegral
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [f]
      rw [localTracePairing_eq_row, e.apply_symm_apply]
      exact mul_comm _ _

end Langlands.Automorphic.DivisionZeta
