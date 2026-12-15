import Langlands.Covering.KazhdanPatterson.KPTraceRealizedOperator
import Langlands.Covering.KazhdanPatterson.KPTraceLinearRegularity
import Langlands.Covering.KazhdanPatterson.KPTraceCoverInsert

/-! # Word trace identities from local matching -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
set_option maxRecDepth 8192
local notation "Z" => Subgroup.center (D).cocycle.Extension
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "ω" => fun χ => kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom
open BaseChange JacquetLanglands
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "σ" => C.rationalLift
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "P" => kpSplitCentreQuotientProjection D (Nat.succ_ne_zero r)

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation
open scoped _root_.CategoryTheory.MonObj

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
open GeneralLinearGroupPoints
local notation "μG₀" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
variable {S₀ : Finset (Global.FinitePlace K)}
local notation "W" => {v // v ∉ S₀}
local notation "Letter" => W × Fin (r + 2) × Bool
local notation "i" => fun v : W => (Sum.inl v.val : V)

/-- Matching at a finite exceptional set, with the normalized tame factors elsewhere.
The set and the elliptic place may depend on the factors. -/
def MatchingFactors [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
    (ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ) (η₀ : ∀ w : V, Subgroup.center (B w) →* ℂˣ)
    (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ) : Prop :=
  ∃ S v, C.TameOutside m p ξ η₀ S f u ∧ (∀ w ∈ S, C.LocalTest w (f w) (u w)) ∧
    C.LocalMatching S v f (fun w => centerAverage (m w) (ξ w) (f w)) u
      (fun w => centerAverage (p w) (η₀ w) (u w))

variable {G : {v // v ∉ S₀} → Type} [∀ w, Group (G w)] [∀ w, TopologicalSpace (G w)]
  [∀ w, IsTopologicalGroup (G w)] [∀ w, MeasurableSpace (G w)] [∀ w, BorelSpace (G w)]
  [∀ w, SecondCountableTopology (G w)] [∀ w, T2Space (G w)] [∀ w, LocallyCompactSpace (G w)]
  [CompactSpace (AdeleQuotient K)]

/-- The same two operators realize the traces of every word. -/
theorem RealizesTensor.exists_wordOperators [MeasurableSpace H] [MeasurableSpace M]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η₀ : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    (h : C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η₀)
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure]
    [α.IsHaarMeasure] [α.IsMulRightInvariant] (hu : C.kpTraceTameUnitTransfer)
    [∀ w, MeasurableSpace (B w)] (μᵥ : ∀ w : V, Measure (B w))
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (hf : kpTraceLinearRegularity f) (hg : C.CoverRegularity μᵥ u)
    (μt : ∀ w, Measure (G w)) [∀ w, (μt w).IsHaarMeasure]
    (U : ∀ w, OpenSubgroup (G w)) (hU : ∀ w, IsCompact (U w : Set (G w)))
    (F : ∀ w, Fin (r + 2) → Hecke.HeckeAlgebra.Corner (μt w) (U w) (hU w))
    (a : ∀ w : W, G w → B ((i) w)) (j : ∀ w, G w →* (D).cocycle.Extension)
    (he : ∀ w, ⇑(j w) = (D).localEmbedding ((i) w) ∘ a w)
    (hm : ∀ l : List Letter, C.MatchingFactors m p ξ η₀ (kpTraceLinearInsert l f)
      (kpTraceCoverInsert μt U hU D F i a l u))
    {w : Subgroup.center H → ℂ} {z : Subgroup.center M → ℂ} (hw : C.Cutoffs w z) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))] [∀ w, (p w).IsHaarMeasure]
      [∀ w, BorelSpace (B w)] [∀ w, (μᵥ w).IsHaarMeasure]
      [BorelSpace M] [BorelSpace H] [ν.IsHaarMeasure] [ρ.IsHaarMeasure]
      {δ : Measure (KPAutomorphicQuotient D σ)} (hδ : IsKPQuotientRightInvariant D σ δ),
    δ ≠ 0 → ∀ [IsFiniteMeasure δ] {μG : Measure M} [μG.IsHaarMeasure] [μG.IsMulRightInvariant],
    μG.map P = μG₀ → (∀ w, Continuous (j w)) →
    ∀ (hc : ∀ w x, Continuous fun g => kpL2RightAction δ hδ (j w g) x),
    let X := kpTraceAdelicLinearTest (Nat.succ_ne_zero r) n α b f
    let Y := kpTraceAdelicCoverTest D C.levels C.proj (Nat.succ_ne_zero r)
      (fun a => Subtype.ext a.property) α t u
    ∃ A T, kpTraceLinearOperator (kpTraceCutoffAverage (Subgroup.center H).subtype ((ω) χ) ν w X) A ∧
      kpTraceTensorOperator D σ hδ Ω C.ε.val μG Y
        (kpTraceCutoffAverage (Subgroup.center M).subtype ψ ρ z Y) T ∧
      ∀ (l : List Letter) (s : ℝ), kpTraceLinearWordTrace A (fun _ => s) s l =
        operatorTrace (kpDiscreteWordOperator (G := G) hδ μt j hc U hU F l ∘L T) := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  let := kpTraceNormOneRational_discrete K (r+1)
  let := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj (Nat.succ_ne_zero r)
  intro _ _ _ _ _ _ _ _ δ hδ hn _ μG _ _ hμ hj hc X Y
  obtain ⟨ht,_,_,_,_,_,h₂,hsc,_,hlc,_,_,_,htm,hkm,hsm⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : T2Space H := Topology.IsEmbedding.subtypeVal.t2Space
  have hZ : IsClosed (Subgroup.center H : Set H) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  let : LocallyCompactSpace (Subgroup.center H) := hZ.locallyCompactSpace
  let : SecondCountableTopology (Subgroup.center H) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hfac : kpTraceTensorFactors D C.ε.val f u := by
    obtain ⟨_,_,ho,hs,_⟩ := hm []
    exact ho.assemble C (h.averages C) hs
  obtain ⟨A,hA,hL⟩ := kpTraceLinearRegularity.word («V» := S₀) n α b ν
    (h.rational C).1.1 hw.1 hfac.1 hfac.2.1 hfac.2.2.1 hf
  obtain ⟨T,hT,_⟩ := h.exists_coverOperator C μᵥ hfac hg hw hδ hn μG
  refine ⟨A,T,hA,hT,fun l s => ?_⟩
  obtain ⟨_,_,ho,hs,hl⟩ := hm l
  obtain ⟨h₀,h₁⟩ := kpTraceLinearUnitary.haar (K := K) (r := r)
  have hR := kpTraceCoverInsert.trace μt U hU D C.levels C.proj hσ hδ (Nat.succ_ne_zero r)
    (fun a => Subtype.ext a.property) F hn i a j hj he hc hfac α t μG ρ h.2.1 hw.2 hT l
  exact (h.compare C hu ho hs hl hw hμ (hL l s) hR).symm

end KPTraceCoverData
end Langlands.KazhdanPatterson
