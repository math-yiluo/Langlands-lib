import Langlands.Covering.KazhdanPatterson.KPCoverFixedType
import Langlands.Covering.KazhdanPatterson.KPLinearCellWeight

/-! # Evaluation of projected genuine discrete weights -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option quotPrecheck false
set_option maxRecDepth 8192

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
local notation "σ" => (fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)
local notation "G" => (fun v : V => ((σ) v).Extension)
local notation "A" => InfiniteAdelicGL K (r+1)
variable (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift

open Langlands.UnitaryOccurrence Langlands.TraceFormula.IsotypicTrace
open scoped _root_.InnerProductSpace

local notation "k" => (fun v : V => kpFinitePlaceTwistedAdelicEmbedding hζ v.val c C.hc C.ρ C.hJ C.s C.hs)
local notation "ε" => (fun v : V => kpFinitePlaceCoefficientCharacter hζ v.val C.ε.val C.ε.property)
local notation "Obj" => (fun v : V => KPCellCompetitor (σ v) (D v) (ε v))
local notation "Test" => SmoothCompactKernel K (r+1)
local notation "Idx" ν:max h:max => {X : Submodule ℂ (Lp ℂ 2 ν) // IsKPDiscreteAutomorphicRepresentation ν h C.ε.val X}

open GeneralLinear.BlockShape Hecke.TestFunction BaseChange CompletionPadic
local notation "Fv" => (fun v : V => (HeightOneSpectrum.adicAbv K v.val).Completion)
local notation "I₀" => (fun v : V => (singletons (r+1)).leviCongruenceOpenSubgroup (Fv v))

variable (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)

/-- The lift condition selected by a genuine auxiliary cell. -/
def cellTarget (v : V) (z : Fin (r+1) → ℂˣ) (Y : Obj v) : Prop :=
  letI := (D v).topology
  letI : Fintype (rootsOfUnity n (Fv v)) := Fintype.ofFinite _
  IsKPCharacterLift (kpFinitePlace_natCast_ne_zero (n := n) v.val)
    (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.val 0 C.hc C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.val) c (D v) (ε v)
    Y.val.obj.representation (kpTupleLinearSeries (padicField v.val) (e v.val) z)

/-- The Haar mass of the lifted congruence subgroup times the order of the
coefficient group, as in the genuine projection trace. -/
def cellMass (v : V) :
    letI := (D v).topology
    letI : MeasurableSpace (G v) := borel _
    Measure (G v) → ℂ := by
  let := (D v).topology
  let : MeasurableSpace (G v) := borel _
  intro μ
  exact (Nat.card (rootsOfUnity n (Fv v)) : ℂ) * (μ.real ((D v).liftSubgroup (I₀ v) : Set (G v)) : ℂ)

variable [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The required genuine local trace identities on the local images of the
fixed type summands. -/
def CoverCellValues (π₀ : A →* (E →L[ℂ] E)) :
    letI := C.topology
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
    ∀ {ν : Measure Q} (_hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (_B : Set (Submodule ℂ (Lp ℂ 2 ν))) (_d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (_t : ℝ)
      (_J : ∀ v, OpenSubgroup (G v)) (_U : Finset V) (_z : V → Fin (r+1) → ℂˣ)
      (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure] (_f : ∀ v, SchwartzBruhat (G v)), Prop := by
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
  intro ν hν hfin B d t J U z μ hμ f
  exact ∀ v ∈ U, ∀ Y ∈ C.cellModel V D v hν '' C.coverFixedType hr h1 V D m π₀ hν B d t J,
    Character.distribution (μ v) Y.val.obj.representation Y.property.1 (f v) =
      if C.cellTarget V D e v (z v) Y then C.cellMass V D v (μ v) else 0

set_option backward.isDefEq.respectTransparency false in
omit [CompleteSpace E] in
/-- The genuine weight on a prescribed infinite type after projection at
all the auxiliary places. -/
theorem traceWeight_cells (π₀ : A →* (E →L[ℂ] E)) :
    letI := C.topology
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
    letI : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
    letI : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
    letI : ∀ v, T2Space (G v) := fun v => (D v).t2Space
    letI : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
    letI : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
      let F := (HeightOneSpectrum.adicAbv K v.val).Completion
      have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
      exact (D v).totallyDisconnectedSpace
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (X : Idx ν hν), X.val ∈ B →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (τ : A →* (H →L[ℂ] H)) (Z : Test → (H →L[ℂ] H)),
    IsIrreducibleUnitaryRepresentation τ → (∀ g, IsIntegratedOperator m τ g (Z g)) →
    UnitarilyEquivalent τ π₀ → C.TraceWeightFactor hr h1 V D m hν B X.val (fun g => operatorTrace (Z g)) →
    ∀ (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ) (J : ∀ v, OpenSubgroup (G v))
      (U : Finset V) (z : V → Fin (r+1) → ℂˣ) (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
      (f : ∀ v, SchwartzBruhat (G v)) (g : Test),
    (∀ v, f v ∈ biInvariant (J v).toSubgroup (J v).toSubgroup) →
    C.CoverCellValues hr h1 V D e m π₀ hν B d t J U z μ f →
    kpDiscreteTraceWeight B (C.traceTest hr h1 V D m ν hν B d t μ f g) X.val =
      if X ∈ C.coverFixedType hr h1 V D m π₀ hν B d t J ∧
          ∀ v ∈ U, C.cellTarget V D e v (z v) (C.cellModel V D v hν X) then
        (∏ v ∈ U, C.cellMass V D v (μ v)) *
        (∏ v ∈ Uᶜ, Character.distribution (μ v) (C.cellModel V D v hν X).val.obj.representation
          (C.cellModel V D v hν X).property.1 (f v)) * operatorTrace (Z g) else 0 := by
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
  intro ν hν hfin B X hx H _ _ _ τ Z hi hint he hz d t J U z μ hμ f g hf ha
  by_cases ht : d X.val = t
  · rw [C.cellModel_weight hr h1 V D m hν B X _ hz d t μ f g ht]
    refine kpCellProduct U _ _ _ _ _ ?_ ?_
    · intro hn
      refine ⟨hx, ht, ?_, H, _, _, _, τ, Z, hi, hint, he, hz⟩
      intro v
      exact kpFixed_of_distribution_ne_zero (μ v) _ (C.cellModel V D v hν X).property.1
        (J := J v) (hf v) (fun h => hn (Finset.prod_eq_zero (Finset.mem_univ v) h))
    · intro h v hv
      exact ha v hv _ ⟨X, h, rfl⟩
  · have h := hz d t μ f g _ (fun v => (C.cellModel V D v hν X).val.obj.representation)
      (fun v => (C.cellModel V D v hν X).property.1)
      (fun v => ⟨C.cellModel_isotypic V D v hν X, (C.cellModel V D v hν X).property.2⟩)
    rw [h, ite_eq_right ht, zero_mul, ite_eq_right (fun h' => ht h'.1.2.1)]

end Langlands.KazhdanPatterson.KPTraceCoverData
