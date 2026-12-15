import Langlands.Covering.KazhdanPatterson.KPPositiveTraceTest
import Langlands.Covering.KazhdanPatterson.KPTraceTestSpectrum
import Langlands.Covering.KazhdanPatterson.KPTraceCentralLabels

/-! # Positive trace detection for a prescribed tame system -/
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3200000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Correspondence Langlands.Unramified Langlands.BaseChange
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)
open Langlands.Automorphic Langlands.TraceFormula Filter
open GeneralLinear.Iwasawa (IsUniformizingElement)

open Langlands.Global.ArchimedeanGL Langlands.TraceFormula.ArchimedeanUnitary
open Langlands.HarmonicAnalysis
open scoped Classical

namespace KPTraceCoverData

variable (V : Finset (Global.FinitePlace K))
local notation "W" => {v // v ∉ V}
local notation "Word" => List (W × Fin (r + 2) × Bool)
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
local notation "F₀" => fun w : W => (HeightOneSpectrum.adicAbv K w.val).Completion
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
variable (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n)
  (ϖ : ∀ w : {v // v ∉ V}, (HeightOneSpectrum.adicAbv K w.val).Completionˣ)
open KPSphericalCuspidalFamily Langlands.HarmonicAnalysis.Distribution
open NormalizedTwoCocycle.Extension (inl)

/-- Tame Satake parameters on a discrete summand, in the Haar convention of
`tameWordOperator`. -/
def tameSystem :
    letI := C.topology
    ∀ {ν : Measure Q} (_hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν],
      Submodule ℂ (Lp ℂ 2 ν) → W → Eigenvalues (r+1) := by
  let := C.topology
  intro ν hν hfin
  let G := fun w : W => ((σ₀) w).Extension
  let S := fun w : W => C.tameSplit w.val (hv w)
  let : ∀ w, TopologicalSpace (G w) := fun w => (S w).topology
  have : ∀ w, IsTopologicalGroup (G w) := fun w => (S w).isTopologicalGroup
  have : ∀ w, T2Space (G w) := fun w => (S w).t2Space
  have : ∀ w, LocallyCompactSpace (G w) := fun w => (S w).locallyCompactSpace
  have : ∀ w, SecondCountableTopology (G w) := fun w => localSplit_secondCountableTopology ((σ₀) w) (S w)
  let : ∀ w, MeasurableSpace (G w) := fun _ => borel _
  have : ∀ w, BorelSpace (G w) := fun _ => ⟨rfl⟩
  let μ : ∀ w, Measure (G w) := fun _ => Measure.haar
  exact fun X w => C.tameParameter w.val (hv w) hν (μ w) (ϖ w) X

variable (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
    (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))
    [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
    (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]
local notation "σ" => fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ
local notation "Gv" => fun v : V => ((σ) v).Extension
local notation "U₀" => kpOutsideLevel C.datum.liftedLevel (Set.range (selected V))

/-- The tame system of a genuine outside-spherical summand occurs with strictly
positive real coefficient in a convergent word expansion with no negative real
weights. -/
theorem exists_positiveTameExpansion :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    letI : ∀ v, TopologicalSpace (Gv v) := fun v => (D v).topology
    letI : ∀ v, MeasurableSpace (Gv v) := fun _ => borel _
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ)
      (μ : ∀ v, Measure (Gv v)) [∀ v, (μ v).IsHaarMeasure],
    let π := kpL2RightAction ν hν
    ν ≠ 0 → (∀ X ∈ B, IsIrreducibleSubrepresentation π X) →
    B.Pairwise (fun X Y => X ⟂ Y) → (sSup B).topologicalClosure = discretePart π →
    C.TraceCentralLabels ν hν B d →
    ∀ X ∈ B, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
    (∃ x ∈ X, x ≠ 0 ∧ ∀ a ∈ U₀, π (C.traceFiniteMap a) x = x) →
    ∃ (f : ∀ v, SchwartzBruhat (Gv v)) (g : SmoothCompactKernel K (r+1)),
      (∀ v, IsAntiGenuine (inl (σ v))
        (kpFinitePlaceCoefficientCharacter hζ v.val C.ε.val C.ε.property).val (f v)) ∧
      let T := C.traceTest hr h1 V D m ν hν B d (d X) μ f g
      let b := kpDiscreteTraceWeight B T
      let u := C.tameSystem V hv ϖ hν
      0 < (b X).re ∧ (∀ Y, 0 ≤ (b Y).re) ∧
      (∀ w : W, ∀ i : Fin (r+2), ∃ R : ℝ, ∀ Y, b Y ≠ 0 →
        ‖standardHeckeScalar (CompletionPadic.padicField w.val) (u Y w) i‖ ≤ R) ∧
      ∀ l : Word, HasSum (fun Y => b Y * (l.map (heckeLetters (u Y))).prod)
        (operatorTrace (C.tameWordOperator V hv ϖ hν l ∘L T)) := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  let : ∀ v, TopologicalSpace (Gv v) := fun v => (D v).topology
  let : ∀ v, MeasurableSpace (Gv v) := fun _ => borel _
  intro ν hν hfin B d μ hμ π hne hB ho hd hl X hX hdis hx
  have hs := C.traceLevelSmoothing_of_centralLabels hr h1 V D m hv ν hν B d hne hl (d X)
  obtain ⟨f,g,ha,hpos,hnn⟩ := C.exists_traceTest_pos hr h1 V D m ν hν B d (d X) μ X hX hdis rfl hs hx
  refine ⟨f,g,ha,hpos,hnn,?_⟩
  have hT := C.traceTest_traceClass hr h1 V D m ν hν B d (d X) μ f g hs
  obtain ⟨hd', hg, hf⟩ := C.traceTest_range hr h1 V D m hv ν hν B d (d X) μ f g
  let G := fun w : W => ((σ₀) w).Extension
  let S := fun w : W => C.tameSplit w.val (hv w)
  let : ∀ w, TopologicalSpace (G w) := fun w => (S w).topology
  have : ∀ w, IsTopologicalGroup (G w) := fun w => (S w).isTopologicalGroup
  have : ∀ w, T2Space (G w) := fun w => (S w).t2Space
  have : ∀ w, LocallyCompactSpace (G w) := fun w => (S w).locallyCompactSpace
  have : ∀ w, SecondCountableTopology (G w) := fun w => localSplit_secondCountableTopology ((σ₀) w) (S w)
  let : ∀ w, MeasurableSpace (G w) := fun _ => borel _
  have : ∀ w, BorelSpace (G w) := fun _ => ⟨rfl⟩
  let μ₀ : ∀ w, Measure (G w) := fun _ => Measure.haar
  obtain ⟨hb, hw⟩ := C.tameWordTrace V hv hν μ₀ ϖ hB ho hd hT hd' hg hf
  exact ⟨fun w i => ⟨_,fun Y hY => hb Y hY w i⟩,hw⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
