import Langlands.Covering.KazhdanPatterson.KPTameWordKernel
import Langlands.Covering.KazhdanPatterson.KPCoverSplitKernel

/-! # Labelled covering word traces as limits of periods -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Analysis Langlands.TraceFormula Langlands.HarmonicAnalysis RestrictedTensor
open Langlands.UnitaryOccurrence KPArchRadial
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open Langlands.Global.ArchimedeanGL Langlands.TraceFormula.ArchimedeanUnitary
open Langlands.TraceFormula.IsotypicTrace

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "D" => C.datum
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
local notation "Z" => (D).cocycle.Extension
local notation "hLift" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
open Filter Langlands.QuotientIntegration RankTwoMoments Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported NNReal _root_.Topology
local notation "M" => Z ⧸ kpSplitCentreLift D
local notation "Γ" => kpSplitCentreRationalSubgroup D C.rationalLift
local notation "X" => LeftQuotient Γ
private local instance : T2Space M := kpSplitCentreQuotient_t2Space D C.levels C.proj
  (Nat.succ_ne_zero r) (fun b => Subtype.ext b.property)
private local instance : LocallyCompactSpace M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).2
private local instance : SecondCountableTopology M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).1
private local instance : DiscreteTopology Γ := kpSplitCentreRational_discreteTopology D C.rationalLift
  hLift C.levels C.proj (Nat.succ_ne_zero r)
private local instance : MeasurableSpace X := borel _
private local instance : BorelSpace X := ⟨rfl⟩
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
variable (V : Finset (FinitePlace K))
variable (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n)
  (ϖ : ∀ w : {v : FinitePlace K // v ∉ V}, (HeightOneSpectrum.adicAbv K w.val).Completionˣ)
  (l : List ({v : FinitePlace K // v ∉ V} × Fin (r+2) × Bool))
variable (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c) (g : SmoothCompactKernel K (r+1))
local notation "τ" => fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ
local notation "G" => fun v : V => ((τ) v).Extension
local notation "ε" => fun v : V => kpFinitePlaceCoefficientCharacter hζ v.val C.ε.val C.ε.property
variable (hV : V.Nonempty)
    (S : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))

/-- The compactly supported kernel attached to an ordered word and the selected tests. -/
def selectedWordKernel :
    letI : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
    ∀ (u : ∀ v, SchwartzBruhat ((G) v)),
    (∀ v a z, u v (inl ((τ) v) a * z) = (((ε) v).val a : ℂ)⁻¹ * u v z) → C_c(Z, ℂ) := by
  let : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
  intro u hu
  have hk := selectedAdelicKernel.regular C hr h1 V g hv hV S u hu
  have ht := tameWordKernel.spec C V hv ϖ l hk.1 hk.2
  exact ⟨⟨C.tameWordKernel V hv ϖ l (C.selectedAdelicKernel hr h1 V g (fun v => u v)), ht.1⟩, ht.2.1⟩

local notation "k" => C.selectedWordKernel V hv ϖ l hr h1 g hV S

theorem selectedWordKernel.antiGenuine :
    letI : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
    ∀ (u : ∀ v, SchwartzBruhat ((G) v))
      (hu : ∀ v a z, u v (inl ((τ) v) a * z) = (((ε) v).val a : ℂ)⁻¹ * u v z),
    kpTraceAntiGenuine (inl (D).cocycle) C.ε (k u hu) := by
  let : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
  intro u hu
  have hk := selectedAdelicKernel.regular C hr h1 V g hv hV S u hu
  exact (tameWordKernel.spec C V hv ϖ l hk.1 hk.2).2.2.1
    (selectedAdelicKernel.antiGenuine C hr h1 V g (fun v => u v))

variable [MeasurableSpace (kpFiniteAdelicCover C.datum)] [BorelSpace (kpFiniteAdelicCover C.datum)]
  (η : Measure (kpFiniteAdelicCover C.datum)) [η.IsHaarMeasure]
  [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (β : Measure (InfiniteAdelicGL K (r+1))) [β.IsHaarMeasure]
variable {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν]
variable (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
  [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  (μ : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)) [μ.IsHaarMeasure]
variable (A : C.CoverPeriodModel hν μ) [IsFiniteMeasure A.volume]
  (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (δ : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ)
local notation "P" => kpLabelSpace hν C.ε.val B δ t
local notation "ρ" => A.volume
local notation "U" => A.unitary.symm
local notation "L" => C.tameWordOperator V hv ϖ hν l

/-- On compact measurable cutoffs exhausting the quotient in measure, the
geometric period minus the complementary cell diagonal recovers the labelled
trace, with a conversion independent of the word and of the label. -/
theorem traceTest_period_limit (hne : ν ≠ 0) (hl : C.TraceCentralLabels ν hν B δ)
    (b : PeriodCells (LeftQuotient (kpSplitCentreRationalSubgroup C.datum C.rationalLift)))
    {E : ℝ → Set X} (hm : ∀ i, MeasurableSet (E i)) (hk : ∀ i, IsCompact (E i))
    (ho : Tendsto (fun i => ρ (E i)ᶜ) atTop (𝓝 0)) :
    letI : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
    letI : ∀ v, MeasurableSpace ((G) v) := fun _ => borel _
    haveI : ∀ v, BorelSpace ((G) v) := fun _ => ⟨rfl⟩
    ∀ (m : ∀ v, Measure ((G) v)) [∀ v, (m v).IsHaarMeasure] (u : ∀ v, SchwartzBruhat ((G) v))
      (hu : ∀ v a z, u v (inl ((τ) v) a * z) = (((ε) v).val a : ℂ)⁻¹ * u v z),
    let T := L ∘L C.fullTraceTest hr h1 V S β ν hν m u g
    let w := C.coverSplitScale α μ /
      ((C.selectedCoverMass V hv hV S η m : ℂ) * C.traceProductScale hr h1 η β)
    let F := C.coverSplitKernel α (k u hu)
    Tendsto (fun i => (∫ x in E i, twistedKernelDiagonal Γ (MonoidHom.id M) (fun _ y => y) F x ∂ρ) -
      ∫ x in E i, b.diagonal («μ» := ρ) (isometryConj U ((w • T) ∘L (P)ᗮ.starProjection)) x ∂ρ)
      atTop (𝓝 (w * operatorTrace (L ∘L C.traceTest hr h1 V S β ν hν B δ t m u g))) := by
  let : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
  let : ∀ v, MeasurableSpace ((G) v) := fun _ => borel _
  have : ∀ v, BorelSpace ((G) v) := fun _ => ⟨rfl⟩
  intro m hm' u hu
  have hp := C.traceTest_projected V hv ϖ hr h1 S β ν hν B δ t m u hne hl g l
  have ha := mul_ne_zero (Complex.ofReal_ne_zero.mpr (C.selectedCoverMass_pos V hv hV S η m).ne')
    (Complex.ofReal_ne_zero.mpr (C.traceProductScale_pos hr h1 η β).ne')
  exact CoverPeriodModel.split_period_limit α A (k u hu) hp ha
    (fun x => C.tameWordOperator_fullTraceTest V hv ϖ l hr h1 g hV S η β hν x m u hu) b hm hk ho

end KPTraceCoverData
end Langlands.KazhdanPatterson
