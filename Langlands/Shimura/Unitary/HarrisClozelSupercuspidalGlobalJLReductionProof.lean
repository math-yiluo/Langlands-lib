import Langlands.Shimura.Unitary.HarrisClozelSupercuspidalGlobalJLReduction
import Langlands.Shimura.Unitary.HarrisClozelSupercuspidalGlobalJLReductionStatement
import Langlands.TraceFormula.DivisionAlgebraCuspidalRangeProductTraceComparisonReduction
import Langlands.TraceFormula.DivisionAlgebraCuspidalSimpleTraceComparisonProof
import Langlands.TraceFormula.DivisionAlgebraRestrictedTestRegularity
import Langlands.TraceFormula.ArchimedeanUnitaryTraceClassProof
import Langlands.TraceFormula.ArchimedeanUnitaryCharacterSeparationReduction
import Langlands.Automorphic.GroupSchemeCompactQuotientL2DecompositionProof
import Langlands.Global.DivisionAlgebraUnitsCompactQuotientProof
import Langlands.JacquetLanglands.JacquetLanglandsMatchingTraceProof
import Langlands.JacquetLanglands.SupercuspidalCoefficientDivisionMatchingProof
import Langlands.Automorphic.GeneralLinearDiscreteCuspidalHeckeIsolationProof

/-! # Global Jacquet–Langlands for a central division algebra: assembly

`divisionAlgebraSupercuspidalGlobalTransfer_of_remaining` and
`harrisClozelSupercuspidalGlobalJL_of_remaining` fill every premise of the reductions
`divisionAlgebraSupercuspidalGlobalTransfer_of_prerequisites` and
`harrisClozelSupercuspidalGlobalJL_of_prerequisites` except three, which remain hypotheses.
`harrisClozelSupercuspidalGlobalJLReduction` proves
`HarrisClozelSupercuspidalGlobalJLReductionStatement`. -/

noncomputable section

namespace Langlands.Shimura.HarrisClozel

open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Automorphic.DivisionHeckeClass Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global Langlands.JacquetLanglands Langlands.TraceFormula

section

open NumberField MeasureTheory
open scoped TensorProduct
open Langlands.Automorphic.GeneralLinearLocalChart Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Shimura.FiniteUnitary OperatorDeterminantSlice

attribute [local instance] globalTransferGLAffine globalTransferGLSmooth
  globalTransferRationalInvariantAddCommGroup globalTransferContinuousRationalAddCommGroup
  globalTransferFiniteSmoothAddCommGroup globalTransferAutomorphicFormsAddCommGroup
  globalTransferStableAddCommGroup globalTransferRealizationAddCommGroup
  globalTransferLocalRealizationAddCommGroup globalTransferLocalGLMeasurable
  globalTransferLocalGLBorel

set_option maxHeartbeats 4000000 in
/-- The global transfer to a central division algebra over a number field, from the inputs
whose proofs are not assembled here: a division algebra at the finite places `v ≠ w`, split at
every other place, and a cuspidal realization trivial on the split centre with irreducible
local components, square-integrable at `v` and `w` and supercuspidal at `v`. -/
theorem divisionAlgebraSupercuspidalGlobalTransfer_of_remaining
    (hfac : GroupSchemeL2RestrictedTraceFactorizationStatement)
    (hfin : DivisionAlgebraHeckeClassFinitenessStatement)
    (hJL : JacquetLanglandsCharZeroStatement.{0, 0, 0})
    {E : Type} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {A : Type} [Ring A] [Algebra E A] [FiniteDimensional E A] [Algebra.IsCentral E A]
    {r : ℕ} (hdim : Module.finrank E A = (r + 1) ^ 2)
    (hdivision : ∀ a : A, a ≠ 0 → IsUnit a)
    {v w : Langlands.Global.FinitePlace E} (hne : v ≠ w)
    (hv : IsDivisionAt E A v) (hw : IsDivisionAt E A w)
    (hsplit : ∀ p : Langlands.Global.FinitePlace E, p ≠ v → p ≠ w → IsSplitAt E A p (r + 1))
    (hsInf : Nonempty (InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing E)))
    {S : CuspidalOperatorRealization E r} (P : CuspidalSpectralPresentation.{0, 0} S)
    (χ : IdeleClassGroup (𝓞 E) E →ₜ* ℂˣ) (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1)
    (hSχ : S.realization.HasCentralCharacter χ) (b : S.realization.UnitaryForm)
    (hb : ComputesBandInnerProduct S.realization b)
    (hCST : CentralSplitTorusCharacterStatement.{0})
    (hDG : IsConnectedReductive (divisionGroup (E := E) (A := A)))
    (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (hP : ∀ p : Langlands.Global.FinitePlace E, (P.localComponent p).IsIrreducible)
    (hsq₁ : (P.localComponent v).IsSquareIntegrable)
    (hsq₂ : (P.localComponent w).IsSquareIntegrable)
    (hsc₁ : (P.localComponent v).IsSupercuspidal) :
    HasGlobalTransfer P hCST hDG v w χ hχ hSχ b hb :=
  divisionAlgebraSupercuspidalGlobalTransfer_of_prerequisites
    (divisionAlgebraCuspidalRangeProductTraceComparison_of_prerequisites
      divisionAlgebraCuspidalSimpleTraceComparison divisionAlgebraRestrictedTestRegularity)
    divisionAlgebraUnitsCompactQuotient groupSchemeCompactQuotientL2Decomposition
    hfac generalLinearDiscreteCuspidalHeckeIsolation hfin archimedeanUnitaryTraceClass
    (archimedeanUnitaryCharacterSeparation_of_traceClass archimedeanUnitaryTraceClass
      archimedeanUnitaryTraceClass)
    hJL jacquetLanglandsMatchingTrace supercuspidalCoefficientDivisionMatching
    hdim hdivision hne hv hw hsplit hsInf P χ hχ hSχ b hb hCST hDG hS hP hsq₁ hsq₂ hsc₁

end

/-- The global statement for the Harris division datum, from the inputs whose proofs are not
assembled here. -/
theorem harrisClozelSupercuspidalGlobalJL_of_remaining
    (hfac : GroupSchemeL2RestrictedTraceFactorizationStatement)
    (hfin : DivisionAlgebraHeckeClassFinitenessStatement)
    (hJL : JacquetLanglandsCharZeroStatement.{0, 0, 0}) :
    HarrisClozelSupercuspidalGlobalJLStatement :=
  harrisClozelSupercuspidalGlobalJL_of_prerequisites
    (divisionAlgebraCuspidalRangeProductTraceComparison_of_prerequisites
      divisionAlgebraCuspidalSimpleTraceComparison divisionAlgebraRestrictedTestRegularity)
    divisionAlgebraUnitsCompactQuotient groupSchemeCompactQuotientL2Decomposition
    hfac generalLinearDiscreteCuspidalHeckeIsolation hfin archimedeanUnitaryTraceClass
    (archimedeanUnitaryCharacterSeparation_of_traceClass archimedeanUnitaryTraceClass
      archimedeanUnitaryTraceClass)
    hJL jacquetLanglandsMatchingTrace supercuspidalCoefficientDivisionMatching

/-- Restricted trace factorization, finiteness of Hecke classes on the division side and the
local Jacquet–Langlands correspondence imply the global statement for the Harris division
datum. -/
theorem harrisClozelSupercuspidalGlobalJLReduction :
    HarrisClozelSupercuspidalGlobalJLReductionStatement :=
  fun hfac hfin hJL => harrisClozelSupercuspidalGlobalJL_of_remaining hfac hfin hJL

end Langlands.Shimura.HarrisClozel
