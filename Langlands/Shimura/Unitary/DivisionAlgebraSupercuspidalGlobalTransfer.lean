import Langlands.Shimura.Unitary.HarrisClozelCuspidalTransfer

/-! # Global transfer to a central division algebra with a supercuspidal division component

Let `E` be a number field and `A` a central division algebra of dimension `(r + 1)²` over `E`
that is a division algebra at two distinct finite places `v ≠ w` and splits at every other
finite place and at the infinite places. A cuspidal realization of `GL_{r+1}` over `E` that is
trivial on the split centre, whose local components are irreducible, square-integrable at `v`
and `w` and supercuspidal at `v`, has a global transfer to the unit group of `A`
(`HasGlobalTransfer`): `divisionAlgebraSupercuspidalGlobalTransfer_of_prerequisites` proves
this from the listed statements. -/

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

/-- Once the trace comparison and the spectral and local inputs hold: for a central division
algebra `A` of dimension `(r + 1)²` over a number field `E`, a division algebra at the finite
places `v ≠ w` and split at every other finite place and at the infinite places, every cuspidal
realization trivial on the split centre with irreducible local components, square-integrable at
`v` and `w` and supercuspidal at `v`, has one closed irreducible summand of the canonical
quotient `L²` of `Aˣ` realizing its local transfers at every finite place and its archimedean
constituent. -/
theorem divisionAlgebraSupercuspidalGlobalTransfer_of_prerequisites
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
    (hLM : SupercuspidalCoefficientDivisionMatchingStatement.{0, 0, 0})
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
    HasGlobalTransfer P hCST hDG v w χ hχ hSχ b hb := by
  let : Nontrivial A := Module.nontrivial_of_finrank_pos (R := E) (by rw [hdim]; positivity)
  let Δ₁ := CompletedAlgebra E A v
  let Δ₂ := CompletedAlgebra E A w
  let : DivisionRing Δ₁ := completedDivisionRing v hv
  let : DivisionRing Δ₂ := completedDivisionRing w hw
  let : TopologicalSpace Δ₁ := moduleTopology (FiniteCompletion E v) Δ₁
  let : TopologicalSpace Δ₂ := moduleTopology (FiniteCompletion E w) Δ₂
  let : IsModuleTopology (FiniteCompletion E v) Δ₁ := ⟨rfl⟩
  let : IsModuleTopology (FiniteCompletion E w) Δ₂ := ⟨rfl⟩
  let : IsTopologicalRing Δ₁ := IsModuleTopology.isTopologicalRing (FiniteCompletion E v) Δ₁
  let : IsTopologicalRing Δ₂ := IsModuleTopology.isTopologicalRing (FiniteCompletion E w) Δ₂
  let : Algebra.IsCentral (FiniteCompletion E v) Δ₁ := completedAlgebra_isCentral v
  let : Algebra.IsCentral (FiniteCompletion E w) Δ₂ := completedAlgebra_isCentral w
  let : ValuativeRel (FiniteCompletion E v) := (CompletionPadic.topologicalData v).valuativeRel
  let : ValuativeRel (FiniteCompletion E w) := (CompletionPadic.topologicalData w).valuativeRel
  let : IsNonarchimedeanLocalField (FiniteCompletion E v) :=
    (CompletionPadic.topologicalData v).localField
  let : IsNonarchimedeanLocalField (FiniteCompletion E w) :=
    (CompletionPadic.topologicalData w).localField
  let : LocallyCompactSpace Δ₁ˣ := units_locallyCompactSpace (FiniteCompletion E v) Δ₁
  let : LocallyCompactSpace Δ₂ˣ := units_locallyCompactSpace (FiniteCompletion E w) Δ₂
  let : T2Space Δ₁ˣ := units_t2Space (FiniteCompletion E v) Δ₁
  let : T2Space Δ₂ˣ := units_t2Space (FiniteCompletion E w) Δ₂
  let : MeasurableSpace Δ₁ˣ := borel _
  let : MeasurableSpace Δ₂ˣ := borel _
  let : BorelSpace Δ₁ˣ := ⟨rfl⟩
  let : BorelSpace Δ₂ˣ := ⟨rfl⟩
  let ν₁ : Measure Δ₁ˣ := Measure.haar
  let ν₂ : Measure Δ₂ˣ := Measure.haar
  let t₁ : CompletedAlgebra E A v ≃ₐ[FiniteCompletion E v] Δ₁ := AlgEquiv.refl
  let t₂ : CompletedAlgebra E A w ≃ₐ[FiniteCompletion E w] Δ₂ := AlgEquiv.refl
  have hd₁ : Module.finrank (FiniteCompletion E v) Δ₁ = (r + 1) ^ 2 := by
    exact Module.finrank_baseChange.trans hdim
  have hd₂ : Module.finrank (FiniteCompletion E w) Δ₂ = (r + 1) ^ 2 := by
    exact Module.finrank_baseChange.trans hdim
  let hGL := isConnectedReductive_generalLinear E (Fin (r + 1))
  obtain ⟨C, hM⟩ := exists_cuspidalDivisionAlgebraTraceData A hcompare hdim parabolicDynamic
    hDG hGL hne t₁ t₂ (matrixTraceHaar E r v) ν₁ (matrixTraceHaar E r w) ν₂ hsplit hsInf
  exact transfer_of_cuspidalMatchingTraces C t₁ t₂ ν₁ ν₂ P hDG hM hCST
    hcompact hdecomp hfac hisolate hfin hArch hsep hJL hLc hLM
    hdim hdivision hv hw hd₁ hd₂ hS hne hP hsq₁ hsq₂ hsc₁

end Langlands.Shimura.HarrisClozel
