import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalGlobalTransfer

/-! # Global Jacquet–Langlands for the Harris division algebra from the cuspidal trace comparison

`harrisClozelSupercuspidalGlobalJL_of_prerequisites` specializes
`divisionAlgebraSupercuspidalGlobalTransfer_of_prerequisites` to the Harris division datum: the
second division place is the conjugate of the first, and the algebra splits at the infinite
places because the CM field is totally complex. -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 16000000

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct Classical

namespace Langlands.Shimura.HarrisClozel

open Langlands.Analysis Langlands.Archimedean
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Automorphic.DivisionHeckeClass
open Langlands.Automorphic.GeneralLinearLocalChart Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.JacquetLanglands Langlands.Shimura.FiniteUnitary
open Langlands.TraceFormula Langlands.TraceFormula.ArchimedeanUnitary
open OperatorDeterminantSlice

attribute [local instance] globalTransferGLAffine globalTransferGLSmooth
  globalTransferRationalInvariantAddCommGroup globalTransferContinuousRationalAddCommGroup
  globalTransferFiniteSmoothAddCommGroup globalTransferAutomorphicFormsAddCommGroup
  globalTransferStableAddCommGroup globalTransferRealizationAddCommGroup
  globalTransferLocalRealizationAddCommGroup globalTransferLocalGLMeasurable
  globalTransferLocalGLBorel

/-- Once the trace comparison and the spectral inputs hold, the global statement for the Harris
division datum follows from the general transfer to a central division algebra. -/
theorem harrisClozelSupercuspidalGlobalJL_of_prerequisites
    (hcompare : DivisionAlgebraCuspidalRangeProductTraceComparisonStatement)
    (hcompact : DivisionAlgebraUnitsCompactQuotientStatement)
    (hdecomp : GroupSchemeCompactQuotientL2DecompositionStatement.{0})
    (hfac : GroupSchemeL2RestrictedTraceFactorizationStatement)
    (hisolate : GeneralLinearDiscreteCuspidalHeckeIsolationStatement)
    (hfin : DivisionAlgebraHeckeClassFinitenessStatement)
    (hArch : ArchimedeanUnitaryTraceClassStatement.{0, 0})
    (hsep : ArchimedeanUnitaryCharacterSeparationStatement.{0, 0, 0, 0})
    (hJL : JacquetLanglandsCharZeroStatement.{0, 0, 0})
    (hLc : JacquetLanglandsMatchingTraceStatement.{0, 0, 0})
    (hLM : SupercuspidalCoefficientDivisionMatchingStatement.{0, 0, 0}) :
    HarrisClozelSupercuspidalGlobalJLStatement := by
  intro E₀ E A _ _ _ _ _ _ _ _ _ _ _ _ _ _ r D S P v χ hχ hSχ b hb
  let : FiniteDimensional E A := D.finite
  let G := divisionGroup (E := E) (A := A)
  let w := Langlands.Global.Harris.conjPlace E v
  change ∀ (hCST : CentralSplitTorusCharacterStatement.{0}) (hDG : IsConnectedReductive G), _
  intro hCST hDG hS hne hdivision hv hw hsplit hP hsq₁ hsq₂ hsc₁ _hsc₂
  let : Algebra.IsCentral E A := D.central
  let : IsSimpleRing A := D.simple
  exact divisionAlgebraSupercuspidalGlobalTransfer_of_prerequisites hcompare hcompact hdecomp
    hfac hisolate hfin hArch hsep hJL hLc hLM D.dimension hdivision hne hv hw hsplit
    (InfiniteAdeleMatrixChart.nonempty_infiniteAdeleRing_tensor_equiv_matrix E A (r + 1)
      D.dimension)
    P χ hχ hSχ b hb hCST hDG hS (fun p => (hP p).1) hsq₁ hsq₂ hsc₁

end Langlands.Shimura.HarrisClozel
