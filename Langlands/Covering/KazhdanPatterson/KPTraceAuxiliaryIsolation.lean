import Langlands.Covering.KazhdanPatterson.KPTraceAuxiliaryWordOperators
import Langlands.Covering.KazhdanPatterson.KPTraceSphericalWords

/-! # Isolation using an auxiliary pair and regular power support -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open GlobalClassFieldTheory.Reciprocity Langlands.ClassFieldTheory.Global.Artin
open Automorphic CompletionPadic Langlands.Unramified Correspondence TraceFormula HarmonicAnalysis
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] {r : ℕ}
open KPSphericalCuspidalFamily
attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace

namespace KPTraceCoverData
variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c) {S₀ : Finset (Global.FinitePlace K)}
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "W" => {v // v ∉ S₀}
local notation "i" => fun v : W => (Sum.inl v.val : V)
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)

private local instance (v : Global.FinitePlace K) : SecondCountableTopology (FiniteLocalGL K (r+1) v) :=
  (padicField v).canonicalTopologicalData.generalLinearSecondCountableTopology (r+1)
private local instance (v : Global.FinitePlace K) : T2Space (FiniteLocalGL K (r+1) v) :=
  (padicField v).canonicalTopologicalData.generalLinearT2Space (r+1)
private local instance (v : Global.FinitePlace K) : LocallyCompactSpace (FiniteLocalGL K (r+1) v) :=
  (padicField v).canonicalTopologicalData.generalLinearLocallyCompactSpace (r+1)
private local instance (v : Global.FinitePlace K) : (sphericalHaar (padicField v) r).IsHaarMeasure :=
  sphericalHaar_isHaar (padicField v) r

section Words
local notation "A" => Fin (r+2) × Bool
variable {G : {v // v ∉ S₀} → Type} [∀ w, Group (G w)] [∀ w, TopologicalSpace (G w)]
  [∀ w, IsTopologicalGroup (G w)] [∀ w, MeasurableSpace (G w)] [∀ w, BorelSpace (G w)]
  [∀ w, SecondCountableTopology (G w)] [∀ w, T2Space (G w)] [∀ w, LocallyCompactSpace (G w)]
  (ν : ∀ w, Measure (G w)) [∀ w, (ν w).IsHaarMeasure]
  (U : ∀ w, OpenSubgroup (G w)) (hU : ∀ w, IsCompact (U w : Set (G w)))
  (F : ∀ w, Fin (r+2) → Hecke.HeckeAlgebra.Corner (ν w) (U w) (hU w))
  (a : ∀ w : {v // v ∉ S₀}, G w → (C.datum.localCocycle (.inl w.val)).Extension)
theorem MatchedTensor.words [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    {S : Finset V} {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (hm : C.MatchedTensor m p ξ η S f u) (hS : ∀ w : W, (i) w ∉ S)
    (hbase : ∀ v ∈ S₀, Sum.inl v ∈ S) (h : C.TensorAverages m p ξ η)
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure] :
    letI := C.topology
    letI := C.group
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))] [∀ w, (p w).IsHaarMeasure],
    let g := fun w => centerAverage (m w) (ξ w) (f w)
    let k := fun w => centerAverage (p w) (η w) (u w)
    (∀ w, Continuous (a w)) →
    (∀ w : W, C.WordMatch ν U hU F a w (g ((i) w)) (k ((i) w))) →
    ∀ l : List (W × A), C.MatchedOutside S₀ m p ξ η (kpTraceLinearInsert l f)
      (kpTraceCoverInsert ν U hU D F i a l u) := by
  let := C.topology
  let := C.group
  intro _ _ g k ha hw l
  obtain ⟨ht,hs,hfin,hinf⟩ := hm
  let R : Finset V := (l.map (fun t => (i) t.1)).toFinset
  let f' := kpTraceLinearInsert l f
  let u' := kpTraceCoverInsert ν U hU D F i a l u
  have mem (w : V) (hR : w ∈ R) : ∃ y : W, (i) y = w := by
    obtain ⟨t,_,ht'⟩ := List.mem_map.mp (List.mem_toFinset.mp hR)
    exact ⟨t.1,ht'⟩
  have disj (w : V) (hR : w ∈ S) : w ∉ R := by
    intro hr
    obtain ⟨y,rfl⟩ := mem w hr
    exact hS y hR
  have away (w : V) (hR : w ∉ R) : f' w = f w ∧ u' w = u w := by
    have hn : ∀ t ∈ l, w ≠ (i) t.1 := fun t htl e => hR
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,htl,e.symm⟩))
    unfold f' u' kpTraceLinearInsert kpTraceCoverInsert
    exact ⟨kpTraceInsertWordAt.away _ _ _ _ l f w hn,kpTraceInsertWordAt.away _ _ _ _ l u w hn⟩
  have atw (w : W) := by
    obtain ⟨htame,hξ,hη,_⟩ := ht _ (hS w)
    exact C.wordFactors ν U hU F a w l (m ((i) w)) (p ((i) w)) htame hξ hη
      (hw w) (ha w) (ht.assemble C h hs)
  refine ⟨S ∪ R,fun v hv => Finset.mem_union_left _ (hbase v hv),?_,?_,?_,?_⟩
  · intro w hn
    have heq := away w (fun hr => hn (Finset.mem_union_right _ hr))
    change _ ∧ _ ∧ _ ∧ f' w = _ ∧ u' w = _
    rw [heq.1,heq.2]
    exact ht w (fun hh => hn (Finset.mem_union_left _ hh))
  · intro w hu
    rcases Finset.mem_union.mp hu with hh | hh
    · have heq := away w (disj w hh)
      change C.LocalTest w (f' w) (u' w)
      rw [heq.1,heq.2]
      exact hs w hh
    obtain ⟨y,rfl⟩ := mem w hh
    exact (atw y).1
  · intro y hy
    rcases Finset.mem_union.mp hy with hh | hh
    · have heq := away _ (disj _ hh)
      dsimp only
      rw [show kpTraceLinearInsert l f _ = _ from heq.1,show kpTraceCoverInsert ν U hU D F i a l u _ = _ from heq.2]
      exact hfin _ hh
    obtain ⟨z,hz'⟩ := mem _ hh
    have hzy : z.val = y := Sum.inl.inj hz'
    subst y
    exact (atw z).2
  · intro y hy
    obtain ⟨s,hs',hm'⟩ := hinf y hy
    refine ⟨s,hs',fun z => ?_⟩
    have heq := away (.inr z) (by
      intro hr
      obtain ⟨_,hh⟩ := mem _ hr
      contradiction)
    dsimp only
    rw [show kpTraceLinearInsert l f _ = _ from heq.1,show kpTraceCoverInsert ν U hU D F i a l u _ = _ from heq.2]
    exact hm' z

end Words
open private linear_letter cover_letter from Langlands.Covering.KazhdanPatterson.KPTraceSphericalWords

open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
local notation "Z" => Subgroup.center (D).cocycle.Extension
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "Letter" => W × Fin (r + 2) × Bool
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
open GeneralLinear.Iwasawa (IsUniformizingElement)

/-- The tensor realization supplies the local restrictions. Orbital transfer
for spherical functions then gives matching of every ordered insertion. -/
theorem RealizesTensor.matchedOutsideWords [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η₀ : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    (h : C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η₀)
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure]
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (hmatch : C.MatchedTensor m p ξ η₀ (S₀.disjSum Finset.univ) f u)
    (ho : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1)
    (hv : ∀ w : W, (Sum.inl w.val : V) ∈ kpNumberFieldTamePlaces (K := K) n) :
    letI := C.topology
    letI := C.group
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))] [∀ w, (p w).IsHaarMeasure],
    let G := fun w : W => ((σ₀) w).Extension
    let S := fun w : W => C.tameSplit w.val (hv w)
    let topG : ∀ w, TopologicalSpace (G w) := fun w => (S w).topology
    let tg : ∀ w, IsTopologicalGroup (G w) := fun w => (S w).isTopologicalGroup
    let t₂ : ∀ w, T2Space (G w) := fun w => by
      have := LocalFieldTopology.generalLinear_t2Space (HeightOneSpectrum.adicAbv K w.val).Completion (r+1)
      exact (S w).t2Space
    let _sc : ∀ w, SecondCountableTopology (G w) := fun w =>
      localSplit_secondCountableTopology ((σ₀) w) (S w)
    let ms : ∀ w, MeasurableSpace (G w) := fun _ => borel _
    let bs : ∀ w, BorelSpace (G w) := fun _ => ⟨rfl⟩
    ∀ (μt : ∀ w, Measure (G w)) [∀ w, (μt w).IsHaarMeasure]
      (ϖ : ∀ w : W, (HeightOneSpectrum.adicAbv K w.val).Completionˣ),
    (∀ w : W, IsUniformizingElement (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K w.val).Completion) (ϖ w)) →
    let U := fun w : W => kpLiftOpenSubgroup ((σ₀) w) (S w)
    let hU := fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
    let F := fun w : W => kpCoverStandardTest ((σ₀) w) (μt w) (U w) (hU w) (ϖ w)
    let a := fun w : W => ⇑(C.traceLocalEquiv w.val)
    (∀ l : List Letter, C.MatchedOutside S₀ m p ξ η₀ (kpTraceLinearInsert l f)
      (kpTraceCoverInsert (G := G) μt U hU D F i a l u)) := by
  let := C.topology
  let := C.group
  intro _ _ G S topG tg t₂ sc ms bs μt hμt ϖ hϖ U hU F a
  have lc : ∀ w, LocallyCompactSpace (G w) := fun w => by
    have := LocalFieldTopology.generalLinear_locallyCompactSpace (HeightOneSpectrum.adicAbv K w.val).Completion (r+1)
    exact (S w).locallyCompactSpace
  have hR (w : W) : (i) w ∉ S₀.disjSum (Finset.univ : Finset (NumberField.InfinitePlace K)) :=
    fun hw => w.property (Finset.inl_mem_disjSum.mp hw)
  have hpair := hmatch.1.sphericalPair C χ Ω h.1 h.2.2.2.1 h.2.2.2.2.1
  refine MatchedTensor.words (G := G) C μt U hU F a hmatch hR
    (fun _ hv => Finset.inl_mem_disjSum.mpr hv) (h.averages C) ?_ ?_
  · exact fun w => (C.traceLocalHomeomorph w.val (S w)).symm.continuous
  · intro w l
    obtain ⟨ω,η,hε,hunr,hp,hf,hu⟩ := hpair w.val (hR w)
    have hw := @tameWordMatch K _ _ n r _ hζ c C w.val (hv w) ω η hε hunr hp ho hr
      (topG w) (tg w) (t₂ w) (ms w) (bs w) (μt w) (hμt w) (U w) (hU w) rfl (ϖ w) (hϖ w) _ _ hf hu l
    dsimp only
    erw [linear_letter (r := r) w, cover_letter μt U hU F w]
    exact hw
local notation "ω" => fun χ => kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom
open BaseChange JacquetLanglands
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
local notation "σ" => C.rationalLift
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

local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
  parabolicDynamic hGL
private local instance : CompleteSpace Cusp :=
  (isClosed_canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
    parabolicDynamic hGL).completeSpace_coe
open Langlands.Correspondence Langlands.Unramified CompletionPadic KPSphericalCuspidalFamily
private local instance (w : W) : Semiring (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance
private local instance (w : W) : Algebra ℂ (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance

/-- Isolate one ordinary cuspidal class and the corresponding covering
Satake fibre with prescribed central character. -/
def AuxiliaryIsolationStatement : Prop :=
  ∀ [CompactSpace (AdeleQuotient K)] [MeasurableSpace H] [MeasurableSpace M]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η₀ : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    (_h : C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η₀)
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure]
    [α.IsHaarMeasure] [α.IsMulRightInvariant]
    [∀ w, MeasurableSpace (B w)] (μᵥ : ∀ w : V, Measure (B w))
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (_haux : C.AuxiliaryConditions S₀ μᵥ m p ξ η₀ f u)
    (_hmatch : C.MatchedTensor m p ξ η₀ (S₀.disjSum Finset.univ) f u)
    (_htransfer : KPSphericalOrbitalTransferStatement) (_hr : 2 ≤ r+1)
    (idx : kpTraceLinearIndex r S₀)
    (hv : ∀ w : W, (Sum.inl w.val : V) ∈ kpNumberFieldTamePlaces (K := K) n)
    {w : Subgroup.center H → ℂ} {z : Subgroup.center M → ℂ} (_hw : C.Cutoffs w z),
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))] [∀ w, (p w).IsHaarMeasure]
      [∀ w, BorelSpace (B w)] [∀ w, (μᵥ w).IsHaarMeasure]
      [BorelSpace M] [BorelSpace H] [ν.IsHaarMeasure] [ρ.IsHaarMeasure]
      {δ : Measure (KPAutomorphicQuotient D σ)} (hδ : IsKPQuotientRightInvariant D σ δ),
    δ ≠ 0 → ∀ [hfin : IsFiniteMeasure δ] {μG : Measure M} [μG.IsHaarMeasure] [μG.IsMulRightInvariant],
    μG.map P = μG₀ →
    let G := fun w : W => ((σ₀) w).Extension
    let S := fun w : W => C.tameSplit w.val (hv w)
    let topG : ∀ w, TopologicalSpace (G w) := fun w => (S w).topology
    let _tg : ∀ w, IsTopologicalGroup (G w) := fun w => (S w).isTopologicalGroup
    let _t₂ : ∀ w, T2Space (G w) := fun w => by
      have := LocalFieldTopology.generalLinear_t2Space (HeightOneSpectrum.adicAbv K w.val).Completion (r+1)
      exact (S w).t2Space
    let _sc : ∀ w, SecondCountableTopology (G w) := fun w =>
      localSplit_secondCountableTopology ((σ₀) w) (S w)
    let ms : ∀ w, MeasurableSpace (G w) := fun _ => borel _
    let _bs : ∀ w, BorelSpace (G w) := fun _ => ⟨rfl⟩
    ∀ (μt : ∀ w, Measure (G w)) [∀ w, (μt w).IsHaarMeasure]
      (ϖ : ∀ w : W, (HeightOneSpectrum.adicAbv K w.val).Completionˣ),
    (∀ w : W, IsUniformizingElement (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K w.val).Completion) (ϖ w)) →
    let π := kpL2RightAction δ hδ
    ∀ {𝓑 : Set (Submodule ℂ (Lp ℂ 2 δ))},
    (∀ X ∈ 𝓑, IsIrreducibleSubrepresentation π X) →
    𝓑.Pairwise (fun X Y => X ⟂ Y) → (sSup 𝓑).topologicalClosure = discretePart π →
    let X := kpTraceAdelicLinearTest (Nat.succ_ne_zero r) n α b f
    let Y := kpTraceAdelicCoverTest D C.levels C.proj (Nat.succ_ne_zero r)
      (fun a => Subtype.ext a.property) α t u
    ∃ A T, kpTraceLinearOperator (kpTraceCutoffAverage (Subgroup.center H).subtype ((ω) χ) ν w X) A ∧
      kpTraceTensorOperator D σ hδ Ω C.ε.val μG Y
        (kpTraceCutoffAverage (Subgroup.center M).subtype ψ ρ z Y) T ∧
      let e := fun Z₀ : C.tameTraceIndex S₀ hv hδ 𝓑 => fun w : W =>
        C.tameParameter w.val (hv w) hδ (μt w) (ϖ w) Z₀.val
      let Z₀ := fun y : kpTraceFiber (kpTraceSatakeFamily e) idx => y.val.val
      CompressionSum 𝓑 (fun y : kpTraceCentralIndex hδ Ω Z₀ => Z₀ y.val) T 1
        (linearClassWeight A idx.val)

set_option maxHeartbeats 11000000 in
theorem auxiliaryIsolation : C.AuxiliaryIsolationStatement (S₀ := S₀) := by
  intro _ _ _ _ _ α ν ρ m p b t χ Ω ψ ξ η₀ h _ _ _ _ _ μᵥ f u haux hmatch htransfer hr idx hv w z hw
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro _ _ _ _ _ _ _ _ δ hδ hn hfin μG _ _ hμ G S topG tg t₂ sc ms bs μt hμt ϖ hϖ
    π 𝓑 hi ho hd X Y
  have hm := h.matchedOutsideWords C hmatch htransfer hr hv μt ϖ hϖ
  have hR (w : W) : (i) w ∉ S₀.disjSum (Finset.univ : Finset (NumberField.InfinitePlace K)) :=
    fun hw => w.property (Finset.inl_mem_disjSum.mp hw)
  have ht := hmatch.1
  let j := fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val c C.hc C.ρ C.hJ C.s C.hs
  let hc := fun w : W => C.continuous_twisted_orbit w.val (S w) δ hδ hfin
  let U := fun w : W => kpLiftOpenSubgroup ((σ₀) w) (S w)
  let hU := fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
  let F := fun w : W => kpCoverStandardTest ((σ₀) w) (μt w) (U w) (hU w) (ϖ w)
  let a := fun w : W => ⇑(C.traceLocalEquiv w.val)
  have lc : ∀ w, LocallyCompactSpace (G w) := fun w => by
    have := LocalFieldTopology.generalLinear_locallyCompactSpace (HeightOneSpectrum.adicAbv K w.val).Completion (r+1)
    exact (S w).locallyCompactSpace
  have he (w : W) : ⇑(j w) = (D).localEmbedding ((i) w) ∘ a w := funext (C.traceLocalEquiv_embedding w.val)
  have hj (w : W) : Continuous (j w) := by
    rw [he w]
    exact ((D).continuous_localEmbedding C.levels (.inl w.val)).comp
      (C.traceLocalHomeomorph w.val (S w)).symm.continuous
  obtain ⟨A,T,hA,hT,heq⟩ := C.auxiliaryWordOperators (G := G) h
    (C.tameUnitTransfer_of_unrestricted kpUnitHeckeUnrestricted) μᵥ haux μt U hU F a j he hm hw hδ hn hμ hj hc
  have hfac := ht.assemble C (h.averages C) hmatch.2.1
  have ha : kpTraceLinearFixed S₀ A := by
    refine kpTraceLinearOperator.fixed n α b ν ((ω) χ) w (f := f) ?_ hA
    exact fun v hv' => ⟨_,(ht (.inl v) (hR ⟨v,hv'⟩)).2.2.2.1⟩
  have hclass := isTraceClass_sandwich A (Cusp).orthogonalProjectionOnto (Cusp).subtypeL hA.2.1
  refine ⟨A,T,hA,hT,?_⟩
  exact C.tensorCentralIsolation S₀ A (fun _ => 0) 0 1 ha hclass idx hv hδ μt ϖ hi ho hd hT hR
    (ht.fixed C hfac α t hδ hT) (fun l => (heq l 0).trans (one_mul _).symm)

end KPTraceCoverData
end Langlands.KazhdanPatterson
