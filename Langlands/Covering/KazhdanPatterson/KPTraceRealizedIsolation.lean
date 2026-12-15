import Langlands.Covering.KazhdanPatterson.KPTraceLinearFixed
import Langlands.Covering.KazhdanPatterson.KPTraceTensorIsolation
import Langlands.Covering.KazhdanPatterson.KPUnitHeckeUnrestrictedProof

/-! # Spectral isolation for locally matching words -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000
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

local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
  parabolicDynamic hGL
private local instance : CompleteSpace Cusp :=
  (isClosed_canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
    parabolicDynamic hGL).completeSpace_coe
open Langlands.Correspondence Langlands.Unramified CompletionPadic KPSphericalCuspidalFamily
variable [CompactSpace (AdeleQuotient K)]
private local instance (w : W) : Semiring (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance
private local instance (w : W) : Algebra ℂ (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
local notation "E₀" => Lp ℂ 2 (canonicalMeasure K GLG)

/-- Compression trace at a cuspidal class, with no further selection by a real parameter. -/
def linearClassWeight (A : E₀ →L[ℂ] E₀) : PositiveRankCuspidalClass K → ℂ :=
  kpLinearTraceWeight A (fun _ => 0) 0

private local instance (J : KPLinearIndex K r) : CompleteSpace (cuspidalRealizationClosure K r J.val) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem linearClassWeight_apply (A : E₀ →L[ℂ] E₀) (J : KPLinearIndex K r) :
    linearClassWeight A (kpLinearClass J) = operatorTrace (kpLinearCompression K r A J) := by
  rw [linearClassWeight,kpLinearTraceWeight_apply,ite_eq_left]
  rfl

/-- The compression sum at a fixed ordinary class, for tensors with matching insertions. -/
theorem RealizesTensor.isolate [MeasurableSpace H] [MeasurableSpace M]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η₀ : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    (h : C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η₀)
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure]
    [α.IsHaarMeasure] [α.IsMulRightInvariant]
    [∀ w, MeasurableSpace (B w)] (μᵥ : ∀ w : V, Measure (B w))
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (hf : kpTraceLinearRegularity f) (hg : C.CoverRegularity μᵥ u)
    (idx : kpTraceLinearIndex r S₀) {R : Finset V} (hR : ∀ w : W, Sum.inl w.val ∉ R)
    (ht : C.TameOutside m p ξ η₀ R f u)
    (hv : ∀ w : W, (Sum.inl w.val : V) ∈ kpNumberFieldTamePlaces (K := K) n)
    {w : Subgroup.center H → ℂ} {z : Subgroup.center M → ℂ} (hw : C.Cutoffs w z) :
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
    let _j := fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val c C.hc C.ρ C.hJ C.s C.hs
    let _hc := fun w : W => C.continuous_twisted_orbit w.val (S w) δ hδ hfin
    let U := fun w : W => kpLiftOpenSubgroup ((σ₀) w) (S w)
    let hU := fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
    let F := fun w : W => kpCoverStandardTest ((σ₀) w) (μt w) (U w) (hU w) (ϖ w)
    let a := fun w : W => ⇑(C.traceLocalEquiv w.val)
    (∀ l : List Letter, C.MatchingFactors m p ξ η₀ (kpTraceLinearInsert l f)
      (kpTraceCoverInsert (G := G) μt U hU D F i a l u)) →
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
        (linearClassWeight A idx.val) := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro _ _ _ _ _ _ _ _ δ hδ hn hfin μG _ _ hμ G S topG tg t₂ sc ms bs μt hμt ϖ j hc U hU F a hm
    π 𝓑 hi ho hd X Y
  have lc : ∀ w, LocallyCompactSpace (G w) := fun w => by
    have := LocalFieldTopology.generalLinear_locallyCompactSpace (HeightOneSpectrum.adicAbv K w.val).Completion (r+1)
    exact (S w).locallyCompactSpace
  have he (w : W) : ⇑(j w) = (D).localEmbedding ((i) w) ∘ a w := funext (C.traceLocalEquiv_embedding w.val)
  have hj (w : W) : Continuous (j w) := by
    rw [he w]
    exact ((D).continuous_localEmbedding C.levels (.inl w.val)).comp
      (C.traceLocalHomeomorph w.val (S w)).symm.continuous
  obtain ⟨A,T,hA,hT,heq⟩ := h.exists_wordOperators (G := G) C
    (C.tameUnitTransfer_of_unrestricted kpUnitHeckeUnrestricted) μᵥ hf hg μt U hU F a j he hm hw hδ hn hμ hj hc
  have hfac : kpTraceTensorFactors D C.ε.val f u := by
    obtain ⟨_,_,ht',hs,_⟩ := hm []
    exact ht'.assemble C (h.averages C) hs
  have ha : kpTraceLinearFixed S₀ A := by
    refine kpTraceLinearOperator.fixed n α b ν ((ω) χ) w (f := f) ?_ hA
    exact fun v hv' => ⟨_,(ht (.inl v) (hR ⟨v,hv'⟩)).2.2.2.1⟩
  have hclass := isTraceClass_sandwich A (Cusp).orthogonalProjectionOnto (Cusp).subtypeL hA.2.1
  refine ⟨A,T,hA,hT,?_⟩
  exact C.tensorCentralIsolation S₀ A (fun _ => 0) 0 1 ha hclass idx hv hδ μt ϖ hi ho hd hT hR
    (ht.fixed C hfac α t hδ hT) (fun l => (heq l 0).trans (one_mul _).symm)

end KPTraceCoverData
end Langlands.KazhdanPatterson
