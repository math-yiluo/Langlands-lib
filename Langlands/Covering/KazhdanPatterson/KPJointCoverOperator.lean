import Langlands.Covering.KazhdanPatterson.KPJointCoverInsertion
import Langlands.Covering.KazhdanPatterson.KPJointSplitAverage
import Langlands.Covering.KazhdanPatterson.KPJointSplitOperator
import Langlands.Covering.KazhdanPatterson.KPTraceCoverHaar

/-! # Covering convolution for joint tests and ordered words -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory MeasureTheory.Measure Global HarmonicAnalysis KTheory KPArchRadial
open BaseChange JacquetLanglands TraceFormula Langlands.Covering.CentralCover
open Langlands.Covering.GenuineAutomorphic
open scoped NNReal Classical
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0) {he : Even n}

local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "cov" => isFiniteCentralCovering_kpCoverProjection D C.levels C.proj
local notation "hr" => (by decide : (2 : ℕ) ≠ 0)
local notation "d" => kpTraceCoverSplit D C.levels C.proj hr (fun b => Subtype.ext b.property)
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space E := (cov).t2Space
private local instance : T2Space M := kpSplitCentreQuotient_t2Space D C.levels C.proj hr
  (fun b => Subtype.ext b.property)
private local instance : SecondCountableTopology M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).1
private local instance : LocallyCompactSpace M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).2
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology

variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ) [IsFiniteMeasure δ]
    [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
    (μ : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)) [μ.IsHaarMeasure]
    {T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he}
    {a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (placeCompletion K (.inr v))) → ℂ}
    {f : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
    (hk : Continuous (kpJointFullCoverTest T a u)) (hK : HasCompactSupport (kpJointFullCoverTest T a u))
local notation "H" => Lp ℂ 2 δ
local notation "R" => kpSplitCentreQuotientAction D δ hδ

section QuotientAction
omit [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
omit [IsFiniteMeasure δ] in
private theorem quotient_norm (m : M) (x : H) : ‖R m x‖ = ‖x‖ := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) m
  exact (kpL2RightTranslate δ hδ g).norm_map x

private theorem quotient_continuous (x : H) : Continuous fun m => R m x := by
  apply (QuotientGroup.isQuotientMap_mk (kpSplitCentreLift D)).continuous_iff.mpr
  exact continuous_kpL2RightAction_orbit hδ hσ C.levels C.proj hr (fun b => Subtype.ext b.property) x
end QuotientAction

/-- Convolution on the covering automorphic space, with the split normalization of degree `n`. -/
def jointCoverOperator : H →L[ℂ] H :=
  kpTraceSplitOperator d α n μ R (C.quotient_norm hδ) (C.quotient_continuous hδ) hk hK

theorem jointCoverOperator.apply (h : kpJointFiniteData C f u) (hT : ∀ v, MatchesSplitScalar (T v))
    (x : H) : C.jointCoverOperator hδ α μ hk hK x =
      ∫ m, kpJointCoverTest T (kpJointSplitSource α a) u m • R m x ∂μ :=
  congrArg (fun b : M → ℂ => ∫ m, b m • R m x ∂μ) (h.fullCoverTest_normalized α a hT)

section Full
open Langlands.GroupScheme _root_.AlgebraicGeometry
private local instance : LocallyOfFiniteType (kpLinearScheme K 2).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin 2)).smooth
  inferInstance
private local instance : MeasurableSpace E := borel _
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : LocallyCompactSpace E := (cov).locallyCompactSpace
private local instance : SecondCountableTopology E := (cov).secondCountableTopology
private local instance : (coverHaarMeasure cov).IsHaarMeasure := isHaarMeasure_coverHaarMeasure cov

theorem jointCoverOperator.full (x : H) :
    C.jointCoverOperator hδ α μ hk hK x =
      haarScalarFactor ((α.prod μ).map (d).symm) (coverHaarMeasure cov) •
        ((n : ℂ)⁻¹ • kpTraceCoverIntegral D C.levels C.proj C.rationalLift hδ (kpJointFullCoverTest T a u) x) := by
  refine (kpTraceSplitOperator.full d α n μ R (C.quotient_norm hδ) (C.quotient_continuous hδ)
    (coverHaarMeasure cov) hk hK x).trans ?_
  simp only [kpTraceCoverSplit_apply]
  rfl
end Full

variable {V : Finset (FinitePlace K)} {G : {v // v ∉ V} → Type}
    [∀ w, Group (G w)] [∀ w, TopologicalSpace (G w)] [∀ w, IsTopologicalGroup (G w)]
    [∀ w, MeasurableSpace (G w)] [∀ w, BorelSpace (G w)] [∀ w, SecondCountableTopology (G w)]
    [∀ w, T2Space (G w)] [∀ w, LocallyCompactSpace (G w)]
    (ν : ∀ w, Measure (G w)) [∀ w, (ν w).IsHaarMeasure]
    (U : ∀ w, OpenSubgroup (G w)) (hU : ∀ w, IsCompact (U w : Set (G w)))
    (F : ∀ w, Fin 3 → Hecke.HeckeAlgebra.Corner (ν w) (U w) (hU w))
    (p : ∀ w : {v // v ∉ V}, G w → (C.datum.localCocycle (.inl w.val)).Extension)
    (j : ∀ w, G w →* C.datum.cocycle.Extension) (hj : ∀ w, Continuous (j w))
    (heq : ∀ w, ⇑(j w) = C.datum.localEmbedding (.inl w.val) ∘ p w)
    (hc : ∀ w x, Continuous fun g => kpL2RightAction δ hδ (j w g) x)
local notation "Letter" => {v // v ∉ V} × Fin 3 × Bool
local notation "B" => kpTraceWordTest (m := 1) ν U hU F

set_option maxHeartbeats 7500000 in
include hj heq in
theorem jointCoverOperator.word (h : kpJointFiniteData C f u) (l : List Letter) (x : H) :
    (∫ m, kpTraceNormalizedSplit d α n (kpJointFullCoverTest T a (kpJointWordCover C ν U hU F p l u)) m •
      R m x ∂μ) = kpDiscreteWordOperator (m := 1) hδ ν j hc U hU F l (C.jointCoverOperator hδ α μ hk hK x) := by
  let P (w : Letter) := kpLocalHeckeOperator hδ (ν w.1) (j w.1) (hc w.1) (B w)
  let J := fun w : Letter => (D).localEmbedding (.inl w.1.val) ∘ p w.1
  have hJ (w : Letter) : Continuous (J w) := (congrArg Continuous (heq w.1)).mp (hj w.1)
  have hP (w : Letter) (y : H) : P w y = ∫ z, B w z • R (d (J w z)).2 y ∂ν w.1 := by
    have hJw : J w = ⇑(j w.1) := (heq w.1).symm
    rw [hJw]
    simp only [kpTraceCoverSplit_apply]
    rfl
  refine (congrArg (fun k : E → ℂ => ∫ m, kpTraceNormalizedSplit d α n k m • R m x ∂μ)
    (h.cover_word T a ν U hU F p l)).trans ?_
  exact kpTraceInsertWord.split_integral (X := fun w : Letter => G w.1) d α n μ R
    (C.quotient_norm hδ) (C.quotient_continuous hδ) (fun w => ν w.1) hJ
    (fun w => (B w).continuous) (fun w => (B w).hasCompactSupport) hk hK P hP l x

end Langlands.KazhdanPatterson.KPTraceCoverData
