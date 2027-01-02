import Langlands.Covering.KazhdanPatterson.KPOrdinaryWordCellStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoScalarPeriods

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 320000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic Langlands.TraceFormula Langlands.HarmonicAnalysis
open DiscreteHeckeIsolation GeneralLinearLocalChart ArchimedeanGL GroupSchemeFunctions
open GeneralLinearGroupPoints NumberField IsDedekindDomain CompletionPadic
open Langlands.ClassFieldTheory.Global.Artin

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)


open RankTwoMoments KPArchRadial KPTraceCoverData GlobalClassFieldTheory.Reciprocity
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
private local instance (K : Type) [Field K] [NumberField K] (v : Global.FinitePlace K) :
    TotallyDisconnectedSpace (PlaceGroupPoints K
      (GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)) (.inr v)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K 1 v

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration
open Langlands.Global.RestrictionSplitCentre
open scoped _root_.Topology NNReal
set_option quotPrecheck false
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
open Langlands.Global.GeneralLinearStandardFamily Langlands.Global.ArthurParabolicSpaces
  Langlands.Global.ArthurTruncation Langlands.GroupScheme.RealTorusSpace
attribute [local irreducible] family

/-- For one common unshifted height cutoff, the squared normalized discriminant
turns the scaled ordinary complementary cell integrals into an affine divergence
and the trace of a summable family of unitary lines, up to an error tending to zero. -/
def KPRankTwoOrdinaryCellLinesStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] [T2Space (AdelicGL K 2)],
  let G := GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)
  let N := AdelicGL.determinantNormOne K 2
  let Δ := adelicDeterminantNormOneRational K 2
  let X := LeftQuotient Δ
  letI : MeasurableSpace X := borel _
  haveI : BorelSpace X := ⟨rfl⟩
  let ν := ordinaryPeriodMeasure K 1
  haveI : IsFiniteMeasure ν := finite_ordinaryPeriodMeasure K
  let P := discreteSpectrum K G (isConnectedReductive_generalLinear K (Fin 2))
  let U := kpTraceLinearUnitary K 1
  ∃ (A : Subgroup (AdelicGroupPoints K G))
    (hA : IsIwasawaCompact (Standard.parabolicHom (family K 2).i (family K 2).ν ∅) A)
    (hρ : Function.Bijective (restrictToTorus K (family K 2).i (family K 2).ν ∅)),
    IsMaximalCompactSubgroup K G A ∧
  let D := splitQuotientCutoff K hA hρ 1
  ∀ [LocallyCompactSpace (↥N)] [SecondCountableTopology (↥N)] [MeasurableSpace (↥N)] [BorelSpace (↥N)]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (b : PeriodCells X),
  haveI := (kpTraceLinearUnitary.haar (K := K) (r := 1)).1
  let c := kpTraceLinearSplitScale K 1 α 1
  ∀ (V : Finset (Global.FinitePlace K)) (g : SmoothCompactKernel K 2)
    (f : ∀ v : V, SchwartzBruhat (GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.val).Completion)),
  let B := kpLinearRestrictedAction V g (kpLinearCompletionTests (r := 1) kpTraceCompletion
    kpTraceCompletion.continuous V f)
  IsTraceClass (ordinaryDiscrete (K := K) B) →
  let W := {v // v ∉ V}
  let F := fun (r : ℝ) (l : List (W × ℕ × ℤ)) =>
    let M := jointMomentScale V l
    let T := (M⁻¹ * c) • (ordinaryWordOperator (K := K) V l * B)
    let Q := isometryConj U (T * Pᗮ.starProjection)
    M * ∫ x in D r, @PeriodCells.diagonal X _ _ b ν _ Q x ∂ν
  ∀ w : W, LineAsymptotic atTop id (fun r l =>
    F r ((w,4,-2) :: l) - 8 * F r ((w,2,-1) :: l) + 16 * F r l)

end Langlands.KazhdanPatterson
