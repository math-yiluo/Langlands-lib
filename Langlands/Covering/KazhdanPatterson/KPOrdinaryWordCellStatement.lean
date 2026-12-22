import Langlands.Covering.KazhdanPatterson.KPOrdinaryWordConvolutionStatement
import Langlands.Covering.KazhdanPatterson.KPJointCoverCell
import Langlands.Covering.KazhdanPatterson.KPJointOrdinaryAsymptotic
import Langlands.Covering.KazhdanPatterson.KPTraceLinearUnitary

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

/-- A single ordinary joint period less the cell diagonal on the continuous
spectrum recovers the scaled discrete trace. There is no invariance condition
on the smooth infinite test. -/
def KPOrdinaryWordCellStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    [T2Space (AdelicGL K 2)],
  let G := GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)
  let N := AdelicGL.determinantNormOne K 2
  let Δ := adelicDeterminantNormOneRational K 2
  let X := LeftQuotient Δ
  letI : MeasurableSpace X := borel _
  haveI : BorelSpace X := ⟨rfl⟩
  let ν := ordinaryPeriodMeasure K 1
  let P := discreteSpectrum K G (isConnectedReductive_generalLinear K (Fin 2))
  let U := kpTraceLinearUnitary K 1
  ∀ [LocallyCompactSpace (↥N)] [SecondCountableTopology (↥N)] [MeasurableSpace (↥N)] [BorelSpace (↥N)]
    [IsFiniteMeasure ν] (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (b : PeriodCells X)
    (D : ℝ → Set X), (∀ r, MeasurableSet (D r)) → (∀ r, IsCompact (D r)) →
    Tendsto (fun r => ν (D r)ᶜ) atTop (𝓝 0) →
  haveI := (kpTraceLinearUnitary.haar (K := K) (r := 1)).1
  let c := kpTraceLinearSplitScale K 1 α 1
  ∀ (V : Finset (Global.FinitePlace K)) (g : SmoothCompactKernel K 2)
    (f : ∀ v : V, SchwartzBruhat (GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.val).Completion)),
  let t := kpJointFiniteLinear V (fun v => f v)
  let a := g.val.val ∘ (jointCoordinates K).symm
  let B := kpLinearRestrictedAction V g (kpLinearCompletionTests (r := 1) kpTraceCompletion
    kpTraceCompletion.continuous V f)
  IsTraceClass (ordinaryDiscrete (K := K) B) →
  ∀ (z : ℂ) (l : List ({v // v ∉ V} × ℕ × ℤ)),
  let M := jointMomentScale V l
  let J := (M⁻¹ * c) • (ordinaryWordOperator (K := K) V l * B)
  let Q := isometryConj U (J * Pᗮ.starProjection)
  Tendsto (fun r => ordinaryJointPeriod α V D a t z r l -
    (M * z) * ∫ x in D r, @PeriodCells.diagonal X _ _ b ν _ Q x ∂ν) atTop (𝓝 ((z * c) * ordinaryJointDiscrete V B l))

end Langlands.KazhdanPatterson
