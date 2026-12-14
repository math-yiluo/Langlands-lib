import Langlands.Covering.KazhdanPatterson.KPTraceFiniteCoordinates
import Langlands.Covering.KazhdanPatterson.KPTraceInfiniteSection
import Langlands.Covering.KazhdanPatterson.KPLabelTestOperator

/-! # The test on the automorphic quotient of the KP trace cover -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Global.ArchimedeanGL
open Langlands.TraceFormula.ArchimedeanUnitary Langlands.HarmonicAnalysis
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
  (V : Finset (HeightOneSpectrum (𝓞 K)))

/-- The selected finite places, viewed inside all places. -/
def selected (V : Finset (HeightOneSpectrum (𝓞 K))) : V ↪ KTheory.NumberFieldPlace K :=
  ⟨fun v => .inl v.val, fun _ _ h => Subtype.ext (Sum.inl.inj h)⟩

local notation "U" => kpOutsideLevel C.datum.liftedLevel (Set.range (selected V))
local notation "ι" => (fun v : V => C.traceFiniteInclusion v.val)
local notation "σ" => (fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)
local notation "G" => (fun v : V => ((σ) v).Extension)
local notation "A" => InfiniteAdelicGL K (r+1)
local notation "j" => C.traceFiniteMap
local notation "jInf" => C.traceInfiniteMap hr h1
local notation "W" => {v // v ∉ V}

theorem outside_commute (a : C.datum.RestrictedLocalCovers) (ha : a ∈ U) (v : V) (b : G v) :
    Commute a (ι v b) :=
  kpOutsideLevel_commute_single C.datum.liftedLevel ha (i := .inl v.val) ⟨v, rfl⟩
    (C.traceLocalEquiv v.val b)

theorem outside_mem (w : W) (hw : (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n) {g : (kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ).Extension}
    (hg : g ∈ (C.tameSplit w.val hw).lift.range) : C.traceFiniteInclusion w.val g ∈ U := by
  refine kpOutsideLevel_single C.datum.liftedLevel (i := .inl w.val) ?_
    ((C.traceLocalEquiv_level w.val hw g).mpr hg)
  rintro ⟨v, he⟩
  exact w.property ((Sum.inl.inj he : v.val = w.val) ▸ v.property)

theorem infinite_finite_commute (a : A) (b : C.datum.RestrictedLocalCovers) : Commute (jInf a) (j b) :=
  C.traceInfiniteMap_commute hr h1 a _ (C.traceFiniteMap_mem b)

variable (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))

local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "e" => C.ε.val

theorem continuous_finite_orbit :
    letI := C.topology
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν), IsFiniteMeasure ν →
      ∀ v : V, ∀ x, Continuous fun a => kpL2RightAction ν hν (j (ι v a)) x := by
  let := C.topology
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  intro ν hν hfin v x
  simp only [traceFiniteMap_inclusion]
  exact C.continuous_twisted_orbit v.val (D v) ν hν hfin x

variable [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]

/-- Project to one label and the outside level, and integrate the infinite
and selected finite tests in the automorphic right action. -/
def traceTest :
    letI := C.topology
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
    ∀ (ν : Measure Q) (_hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (_B : Set (Submodule ℂ (Lp ℂ 2 ν))) (_d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (_t : ℝ)
      (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
      (_f : ∀ v, SchwartzBruhat (G v)) (_g : SmoothCompactKernel K (r+1)), Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν := by
  let := C.topology
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  have : ∀ v, SecondCountableTopology (G v) := fun v => localSplit_secondCountableTopology (σ v) (D v)
  intro ν hν hfin B d t μ hμ f g
  exact kpLabelTestOperator hν e B d t (C.traceInfiniteMap hr h1) (C.continuous_infinite_orbit hr h1 ν hν hfin) m g j ι U μ
    (C.continuous_finite_orbit V D ν hν hfin) f

theorem traceTest_range
    (hv : ∀ w : W, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    letI := C.topology
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ)
      (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
      (f : ∀ v, SchwartzBruhat (G v)) (g : SmoothCompactKernel K (r+1)),
    let T := C.traceTest hr h1 V D m ν hν B d t μ f g
    let π := kpL2RightAction ν hν
    (∀ x, T x ∈ discretePart π) ∧ (∀ x, T x ∈ kpGenuineL2 ν hν e) ∧
      ∀ w : W, ∀ b ∈ (C.tameSplit w.val (hv w)).lift.range, ∀ x,
        π (kpFinitePlaceTwistedAdelicEmbedding hζ w.val c C.hc C.ρ C.hJ C.s C.hs b) (T x) = T x := by
  let := C.topology
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  have : ∀ v, SecondCountableTopology (G v) := fun v => localSplit_secondCountableTopology (σ v) (D v)
  intro ν hν hfin B d t μ hμ f g T π
  have hy := kpLabelTestOperator_range hν e B d t jInf (C.continuous_infinite_orbit hr h1 ν hν hfin)
    m g j ι U μ (C.continuous_finite_orbit V D ν hν hfin) f (C.outside_commute V)
    (C.infinite_finite_commute hr h1)
  refine ⟨fun x => (hy x).1, fun x => (hy x).2.1, fun w b hb x => ?_⟩
  rw [← C.traceFiniteMap_inclusion w.val b]
  exact (hy x).2.2 _ (C.outside_mem V w (hv w) hb)

open Langlands.TraceFormula.IsotypicTrace Langlands.UnitaryOccurrence

/-- Hilbert–Schmidt smoothing at each joint level of the labelled spectrum. -/
def traceLevelSmoothing :
    letI := C.topology
    ∀ (ν : Measure Q) (_hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (_B : Set (Submodule ℂ (Lp ℂ 2 ν))) (_d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (_t : ℝ), Prop := by
  let := C.topology
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  intro ν hν hfin B d t
  let R := kpLabelAction hν e B d t
  let τ := R.comp jInf
  let ρ := R.comp j
  have hτ : IsUnitaryRepresentation τ :=
    kpInfiniteRestriction_unitary hν jInf (C.continuous_infinite_orbit hr h1 ν hν hfin)
      _ (kpLabelSpace_invariant hν e B d t)
  have h : ∀ a b, Commute (τ a) (ρ b) := fun a b => (C.infinite_finite_commute hr h1 a b).map R
  exact ∀ L : ∀ v, OpenSubgroup (G v), (∀ v, IsCompact (L v : Set (G v))) →
    let P := kpJointLevel ι U (fun v => (L v).toSubgroup)
    ∀ φ, IsHilbertSchmidt (integratedKernel m (kpLevelAction τ ρ P h)
      (kpLevel_unitary τ ρ P h hτ) φ)

theorem traceTest_traceClass :
    letI := C.topology
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ)
      (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
      (f : ∀ v, SchwartzBruhat (G v)) (g : SmoothCompactKernel K (r+1)),
    C.traceLevelSmoothing hr h1 V D m ν hν B d t →
    IsTraceClass (C.traceTest hr h1 V D m ν hν B d t μ f g) := by
  let := C.topology
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  have : ∀ v, SecondCountableTopology (G v) := fun v => localSplit_secondCountableTopology (σ v) (D v)
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    let F := (HeightOneSpectrum.adicAbv K v.val).Completion
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r + 1)
    exact (D v).totallyDisconnectedSpace
  intro ν hν hfin B d t μ hμ f g hs
  exact kpLabelTestOperator_traceClass hν e B d t jInf (C.continuous_infinite_orbit hr h1 ν hν hfin)
    m g j ι U μ (C.continuous_finite_orbit V D ν hν hfin) f (C.outside_commute V)
    (C.infinite_finite_commute hr h1)
    (fun v _ hv => C.traceFiniteInclusion_commute v.val (fun he => hv (Subtype.ext he))) hs

end Langlands.KazhdanPatterson.KPTraceCoverData
