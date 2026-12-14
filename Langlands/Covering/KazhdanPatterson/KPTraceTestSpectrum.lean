import Langlands.Covering.KazhdanPatterson.KPTraceTest
import Langlands.Covering.KazhdanPatterson.KPTameDiscreteSpectrum

/-! # Outside Hecke words on the labelled quotient test -/
/-! # The covering discrete contribution to the word comparison -/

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

/-- The good-place operator for a word of standard tests and adjoints, using
Haar measure in the topology of each tame splitting. -/
def tameWordOperator :
    letI := C.topology
    ∀ {ν : Measure Q} (_hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν],
      Word → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν := by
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
  let j := fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val c C.hc C.ρ C.hJ C.s C.hs
  let hc := fun w : W => C.continuous_twisted_orbit w.val (S w) ν hν hfin
  let U := fun w : W => kpLiftOpenSubgroup ((σ₀) w) (S w)
  let hU := fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
  let f := fun w : W => kpCoverStandardTest ((σ₀) w) (μ w) (U w) (hU w) (ϖ w)
  exact kpDiscreteWordOperator (G := G) hν μ j hc U hU f

variable [CompactSpace (AdeleQuotient K)] (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
  (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
  (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))
  [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]

local notation "Gv" => (fun v : V => (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension)
local notation "I" => KPSphericalCuspidalFamily n r e V

/-- Joint-level smoothing suffices for the covering contribution, with
uniform bounds and simultaneous identification of every nonzero lift fibre. -/
theorem traceTest_spectrum
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (hϖ : ∀ w, IsUniformizingElement (ValuativeRel.valuation ((F₀) w)) (ϖ w))
    (hgen : ∀ w, HasKPStandardGenerators ((F₀) w) r (ϖ w)) :
    let _top := C.topology
    let _tv : ∀ v, TopologicalSpace (Gv v) := fun v => (D v).topology
    let _mv : ∀ v, MeasurableSpace (Gv v) := fun _ => borel _
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ)
      (μ : ∀ v, Measure (Gv v)) [∀ v, (μ v).IsHaarMeasure]
      (f : ∀ v, SchwartzBruhat (Gv v)) (g : SmoothCompactKernel K (r+1)),
    let π := kpL2RightAction ν hν
    (∀ X ∈ B, IsIrreducibleSubrepresentation π X) →
    B.Pairwise (fun X Y => X ⟂ Y) → (sSup B).topologicalClosure = discretePart π →
    C.traceLevelSmoothing hr h1 V D m ν hν B d t →
    let T := C.traceTest hr h1 V D m ν hν B d t μ f g
    ∃ u, KPSphericalCuspidalFamily.CoverWordSpectrum (fun (i : I) X =>
      X ∈ B ∧ IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X ∧
        ∀ v ∉ V, IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property e ν hν i.val.1 X)
      (kpDiscreteTraceWeight B T) u
      (fun l => operatorTrace (C.tameWordOperator V hv ϖ hν l ∘L T)) := by
  intro top tv mv ν hν hfin B d t μ hμ f g π hB ho hd hs T
  have hT := C.traceTest_traceClass hr h1 V D m ν hν B d t μ f g hs
  obtain ⟨hd', hg, hf⟩ := C.traceTest_range hr h1 V D m hv ν hν B d t μ f g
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
  exact ⟨_, C.tameDiscreteSpectrum e V hr h1 he hv hν μ₀ ϖ hϖ hgen hB ho hd hT hd' hg hf⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
