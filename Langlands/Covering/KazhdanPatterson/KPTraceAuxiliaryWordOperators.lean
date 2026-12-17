import Langlands.Covering.KazhdanPatterson.KPTraceUncutComparison
import Langlands.Covering.KazhdanPatterson.KPTraceAuxiliaryRegularity

/-! # Hecke word traces with an auxiliary removal and a regular place -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
open Automorphic TraceFormula
attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace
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

/-- A variable auxiliary place and a place controlling regularity of powers,
both excluded from the spherical letters. -/
def AuxiliaryConditions (S₀ : Finset (Global.FinitePlace K))
    [ms : ∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [ps : ∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    [∀ w, MeasurableSpace (B w)] (μᵥ : ∀ w : V, Measure (B w))
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
    (ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ) (η₀ : ∀ w : V, Subgroup.center (B w) →* ℂˣ)
    (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ) : Prop :=
  ∃ (v k : Global.FinitePlace K) (d : C.Component v) (a e : ℝ≥0) (x : (C.tracePlace d).Test),
    v ∈ S₀ ∧ k ∈ S₀ ∧ C.AuxiliaryRegularity v μᵥ f u ∧ (C.tracePlace d).IntegralPair x ∧
    f (.inl v) = C.selectedLinear d a x ∧ u (.inl v) = C.selectedCover d e x ∧
    (∀ U : Set (C.tracePlace d).Lin, ∀ hU : (C.tracePlace d).Removal U,
      @SelectedAt K _ _ n r _ hζ c C v d (ms (.inl v)) (ps (.inl v))
        (m (.inl v)) (p (.inl v)) (ξ (.inl v)) (η₀ (.inl v)) a e False (hU.cut x)) ∧
    (∀ g, f (.inl k) g ≠ 0 → IsRegularSemisimple (g ^ n)) ∧
    (∀ y, u (.inl k) y ≠ 0 → IsRegularSemisimple y.right)

/-- A matching set for the inserted factors which still contains all the
prescribed finite places. -/
def MatchedOutside (S₀ : Finset (Global.FinitePlace K))
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
    (ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ) (η₀ : ∀ w : V, Subgroup.center (B w) →* ℂˣ)
    (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ) : Prop :=
  ∃ S, (∀ v ∈ S₀, Sum.inl v ∈ S) ∧ C.MatchedTensor m p ξ η₀ S f u

/-- The original two operators compare on every word of outside letters. -/
def AuxiliaryWordOperatorsStatement : Prop :=
  ∀ {G : W → Type} [∀ w, Group (G w)] [∀ w, TopologicalSpace (G w)]
    [∀ w, IsTopologicalGroup (G w)] [∀ w, MeasurableSpace (G w)] [∀ w, BorelSpace (G w)]
    [∀ w, SecondCountableTopology (G w)] [∀ w, T2Space (G w)] [∀ w, LocallyCompactSpace (G w)]
    [CompactSpace (AdeleQuotient K)] [MeasurableSpace H] [MeasurableSpace M]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η₀ : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    (_h : C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η₀)
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure]
    [α.IsHaarMeasure] [α.IsMulRightInvariant] (_hu : C.kpTraceTameUnitTransfer)
    [∀ w, MeasurableSpace (B w)] (μᵥ : ∀ w : V, Measure (B w))
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (_haux : C.AuxiliaryConditions S₀ μᵥ m p ξ η₀ f u)
    (μt : ∀ w, Measure (G w)) [∀ w, (μt w).IsHaarMeasure]
    (U : ∀ w, OpenSubgroup (G w)) (hU : ∀ w, IsCompact (U w : Set (G w)))
    (F : ∀ w, Fin (r + 2) → Hecke.HeckeAlgebra.Corner (μt w) (U w) (hU w))
    (a : ∀ w : W, G w → B ((i) w)) (j : ∀ w, G w →* (D).cocycle.Extension)
    (_he : ∀ w, ⇑(j w) = (D).localEmbedding ((i) w) ∘ a w)
    (_hm : ∀ l : List Letter, C.MatchedOutside S₀ m p ξ η₀ (kpTraceLinearInsert l f)
      (kpTraceCoverInsert μt U hU D F i a l u))
    {w : Subgroup.center H → ℂ} {z : Subgroup.center M → ℂ} (_hw : C.Cutoffs w z),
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
        operatorTrace (kpDiscreteWordOperator (G := G) hδ μt j hc U hU F l ∘L T)

theorem auxiliaryWordOperators : C.AuxiliaryWordOperatorsStatement (S₀ := S₀) := by
  intro G _ _ _ _ _ _ _ _ _ _ _ _ _ α ν ρ m p b t χ Ω ψ ξ η₀ h _ _ _ _ hu _ μᵥ f u haux
    μt _ U hU F a j he hm w z hw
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
  obtain ⟨v,k,d,a₀,e,x,hv,hk,hreg,hx,hf₀,hu₀,hs,hk₁,hk₂⟩ := haux
  obtain ⟨hf,hg⟩ := hreg.regular C
  have hfac : kpTraceTensorFactors D C.ε.val f u := by
    obtain ⟨_,_,ho,hs,_⟩ := hm []
    exact ho.assemble C (h.averages C) hs
  obtain ⟨A,hA,hL⟩ := kpTraceLinearRegularity.word («V» := S₀) n α b ν
    (h.rational C).1.1 hw.1 hfac.1 hfac.2.1 hfac.2.2.1 hf
  obtain ⟨T,hT,_⟩ := h.exists_coverOperator C μᵥ hfac hg hw hδ hn μG
  refine ⟨A,T,hA,hT,fun l s => ?_⟩
  obtain ⟨h₀,h₁⟩ := kpTraceLinearUnitary.haar (K := K) (r := r)
  have hR := kpTraceCoverInsert.trace μt U hU D C.levels C.proj hσ hδ (Nat.succ_ne_zero r)
    (fun a => Subtype.ext a.property) F hn i a j hj he hc hfac α t μG ρ h.2.1 hw.2 hT l
  obtain ⟨S,hS,htest⟩ := hm l
  have outside (q : Global.FinitePlace K) (hq : q ∈ S₀) (y : Letter) (_ : y ∈ l) :
      (i) y.1 ≠ .inl q := fun h' => y.1.property ((Sum.inl.inj h').symm ▸ hq)
  have away (q : Global.FinitePlace K) (hq : q ∈ S₀) :
      kpTraceLinearInsert l f (.inl q) = f (.inl q) ∧
      kpTraceCoverInsert μt U hU D F i a l u (.inl q) = u (.inl q) := by
    unfold kpTraceLinearInsert kpTraceCoverInsert
    exact ⟨kpTraceInsertWordAt.away _ _ _ _ l f _ (fun y hy => (outside q hq y hy).symm),
      kpTraceInsertWordAt.away _ _ _ _ l u _ (fun y hy => (outside q hq y hy).symm)⟩
  refine (C.uncutComparison α ν ρ m p b t χ Ω ψ ξ η₀ h hu S _ _ htest v k d a₀ e x (hS v hv) hx
    ((away v hv).1.trans hf₀) ((away v hv).2.trans hu₀) hs ?_ ?_ w z hw μG μG₀ hμ ?_ ?_ _ _ (hL l s) hR).symm
  · rw [(away k hk).1]; exact hk₁
  · rw [(away k hk).2]; exact hk₂
  · intro g
    have ht' := C.varyFactors d a₀ e g 0 hfac
    have hr' := (C.auxiliaryRegularity d hreg a₀ e g 0).1
    obtain ⟨A',_,hL'⟩ := kpTraceLinearRegularity.word («V» := S₀) n α b ν
      (h.rational C).1.1 hw.1 ht'.1 ht'.2.1 ht'.2.2.1 hr'
    have eq : kpTraceLinearInsert l (C.varyLinear d a₀ f g) =
        C.varyLinear d a₀ (kpTraceLinearInsert l f) g := by
      unfold kpTraceLinearInsert varyLinear
      exact kpTraceInsertWordAt.update _ _ _ _ l f _ _ (outside v hv)
    rw [← eq]
    exact ⟨_,hL' l s⟩
  · intro y
    have ht' := C.varyFactors d a₀ e 0 y hfac
    have hr' := (C.auxiliaryRegularity d hreg a₀ e 0 y).2
    obtain ⟨T',hT',_⟩ := h.exists_coverOperator C μᵥ ht' hr' hw hδ hn μG
    have eq : kpTraceCoverInsert μt U hU D F i a l (C.varyCover d e u y) =
        C.varyCover d e (kpTraceCoverInsert μt U hU D F i a l u) y := by
      unfold kpTraceCoverInsert varyCover
      exact kpTraceInsertWordAt.update _ _ _ _ l u _ _ (outside v hv)
    rw [← eq]
    exact ⟨_,kpTraceCoverInsert.trace μt U hU D C.levels C.proj hσ hδ (Nat.succ_ne_zero r)
      (fun a => Subtype.ext a.property) F hn i a j hj he hc ht' α t μG ρ h.2.1 hw.2 hT' l⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
