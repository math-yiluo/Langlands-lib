import Langlands.Covering.KazhdanPatterson.KPFixedTypeFibre
import Langlands.Covering.KazhdanPatterson.KPFiniteCellProjection
import Langlands.Covering.KazhdanPatterson.KPTraceWeightFactor
import Langlands.Covering.KazhdanPatterson.KPTameTraceModel

/-! # Genuine discrete summands at a fixed type and finite levels -/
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

/-- A local competitor with its actual isotypy on the global summand. -/
theorem exists_cellModel (v : V) :
    letI := C.topology
    letI := (D v).topology
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (X : Idx ν hν), ∃ Y : Obj v,
      IsKPL2RightTranslationIsotypic ν hν Y.val.obj.representation (k v) X.val := by
  let := C.topology
  have := C.group
  let := (D v).topology
  intro ν hν hfin X
  obtain ⟨U, _, _, τ, ha, his, hi⟩ := kpDiscreteFiniteComponent K n hζ r c C.hc C.ρ C.J C.hJ
    C.s C.hs C.hcoeff C.hTor C.levels C.proj ν hν hfin v.val (D v)
      (C.isHomeomorph_twisted v.val (D v)) X.val X.property.2
  have hg := (kpTraceIsotypic C v.val X.property τ his hi).2
  let Y : KPGenuineSmoothRep.{0,0} (σ v) (D v).topology (ε v) := ⟨SmoothRep.of τ ha.1, hg⟩
  exact ⟨⟨Y, ha, hi⟩, his⟩

/-- Choose the local objects independently of the levels and test functions. -/
def cellModel (v : V) :
    letI := C.topology
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν],
      Idx ν hν → Obj v := by
  let := C.topology
  intro ν hν hfin X
  exact (C.exists_cellModel V D v hν X).choose

theorem cellModel_isotypic (v : V) :
    letI := C.topology
    letI := (D v).topology
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (X : Idx ν hν), IsKPL2RightTranslationIsotypic ν hν
      (C.cellModel V D v hν X).val.obj.representation (k v) X.val := by
  let := C.topology
  let := (D v).topology
  intro ν hν hfin X
  exact (C.exists_cellModel V D v hν X).choose_spec

variable [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Genuine discrete summands with selected label, finite levels and a weight
factor at infinity of the specified unitary type. -/
def coverFixedType (π₀ : A →* (E →L[ℂ] E)) :
    letI := C.topology
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν],
      Set (Submodule ℂ (Lp ℂ 2 ν)) → (Submodule ℂ (Lp ℂ 2 ν) → ℝ) → ℝ →
      (∀ v, OpenSubgroup (G v)) → Set (Idx ν hν) := by
  let := C.topology
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  intro ν hν hfin B d t J
  exact {X | X.val ∈ B ∧ d X.val = t ∧
    (∀ v, Nontrivial (fixedVectors (C.cellModel V D v hν X).val.obj.representation (J v).toSubgroup)) ∧
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (τ : A →* (H →L[ℂ] H)) (Z : Test → (H →L[ℂ] H)),
      IsIrreducibleUnitaryRepresentation τ ∧ (∀ g, IsIntegratedOperator m τ g (Z g)) ∧
      Langlands.TraceFormula.ArchimedeanUnitary.UnitarilyEquivalent (H := H) (E := E) τ π₀ ∧ C.TraceWeightFactor hr h1 V D m hν B X.val (fun g => operatorTrace (Z g))}


set_option backward.isDefEq.respectTransparency false in
/-- Evaluate on the chosen family of local competitors. -/
theorem cellModel_weight :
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
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (X : Idx ν hν) (z : Test → ℂ),
    C.TraceWeightFactor hr h1 V D m hν B X.val z →
    ∀ (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ) (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
      (f : ∀ v, SchwartzBruhat (G v)) (g : Test), d X.val = t →
    kpDiscreteTraceWeight B (C.traceTest hr h1 V D m ν hν B d t μ f g) X.val =
      (∏ v, Character.distribution (μ v) (C.cellModel V D v hν X).val.obj.representation
        (C.cellModel V D v hν X).property.1 (f v)) * z g := by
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
  intro ν hν hfin B X z hz d t μ hμ f g ht
  have h := hz d t μ f g _ (fun v => (C.cellModel V D v hν X).val.obj.representation)
    (fun v => (C.cellModel V D v hν X).property.1)
    (fun v => ⟨C.cellModel_isotypic V D v hν X, (C.cellModel V D v hν X).property.2⟩)
  rw [ite_eq_left ht] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- At a label admitting the trace class estimate there are finitely many
summands with fixed type and levels. -/
theorem finite_coverFixedType (π₀ : A →* (E →L[ℂ] E)) (hi : IsIrreducibleUnitaryRepresentation π₀)
    (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n) :
    letI := C.topology
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ)
      (J : ∀ v, OpenSubgroup (G v)),
    (∀ Y ∈ B, IsIrreducibleSubrepresentation (kpL2RightAction ν hν) Y) →
    B.Pairwise (fun X Y => X ⟂ Y) → (sSup B).topologicalClosure = discretePart (kpL2RightAction ν hν) →
    C.traceLevelSmoothing hr h1 V D m ν hν B d t → (∀ v, IsCompact (J v : Set (G v))) →
    (C.coverFixedType hr h1 V D m π₀ hν B d t J).Finite := by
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
  intro ν hν hfin B d t J hB ho hd hs hJ
  let μ : ∀ v, Measure (G v) := fun _ => Measure.haar
  have : ∀ v, (μ v).IsHaarMeasure := fun v => by dsimp [μ]; infer_instance
  let W := fun (X : Idx ν hν) (f : ∀ v, SchwartzBruhat (G v)) (g : Test) =>
    kpDiscreteTraceWeight B (C.traceTest hr h1 V D m ν hν B d t μ f g) X.val
  have hw (f g) : Summable (fun X => W X f g) := by
    have ht := C.traceTest_traceClass hr h1 V D m ν hν B d t μ f g hs
    have hrange := (C.traceTest_range hr h1 V D m hv ν hν B d t μ f g).1
    exact (hasSum_kpDiscreteTraceWeight hB ho hd ht hrange).summable.comp_injective
      (Subtype.val_injective (p := fun X => IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X))
  apply (finite_kpFixedTypeTerm (P := ↥V) m π₀ μ J hi hJ W hw).subset
  rintro X ⟨_, ht, hfix, H, _, _, _, τ, Z, hir, hint, he, hz⟩
  exact ⟨H, _, _, _, τ, Z, hir, hint, he, _, _, _,
    fun v => (C.cellModel V D v hν X).val.obj.representation,
    fun v => (C.cellModel V D v hν X).property.1, hfix,
    fun f g => C.cellModel_weight hr h1 V D m hν B X _ hz d t μ f g ht⟩

end Langlands.KazhdanPatterson.KPTraceCoverData
