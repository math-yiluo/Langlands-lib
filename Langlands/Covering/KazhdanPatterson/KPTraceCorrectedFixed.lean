import Langlands.Covering.KazhdanPatterson.KPTraceCorrectedIsolation
import Langlands.Covering.KazhdanPatterson.KPTraceRealizedIsolation

/-! # Fixed image and trace isolation for corrected spherical tensors -/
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
variable {S₀ : Finset (Global.FinitePlace K)}
local notation "W" => {v // v ∉ S₀}
local notation "i" => fun v : W => (Sum.inl v.val : V)

local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
  parabolicDynamic hGL
private local instance : CompleteSpace Cusp :=
  (isClosed_canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
    parabolicDynamic hGL).completeSpace_coe
open Langlands.Correspondence Langlands.Unramified CompletionPadic KPSphericalCuspidalFamily
private local instance (w : W) : Semiring (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance
private local instance (w : W) : Algebra ℂ (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
open GeneralLinear.Iwasawa (IsUniformizingElement)
local notation "E" => fun w : W => ((σ₀) w).Extension
local notation "Δ" => ∀ w : W, (E) w →* rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion
local notation "tame" => kpNumberFieldTamePlaces (K := K) n
local notation "d" => kpTraceCoverSplit D C.levels C.proj (Nat.succ_ne_zero r)
  (fun a => Subtype.ext a.property)

namespace CorrectedPlaces

/-- Outside the prescribed set, the operator image is fixed by the split
compact subgroups through the corrected adelic embeddings. -/
def Fixed
    {Ω : Z →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (i) w ∈ tame} {δ₀ : Δ}
    (hΔ : C.CorrectedPlaces Ω S₀ T₀ hv δ₀) :
    letI := C.topology
    letI := (D).adelicTopology
    ∀ {δ : Measure (KPAutomorphicQuotient D C.rationalLift)},
      IsKPQuotientRightInvariant D C.rationalLift δ → (Lp ℂ 2 δ →L[ℂ] Lp ℂ 2 δ) → Prop := by
  let := C.topology
  let := (D).adelicTopology
  intro δ hδ T
  exact ∀ (w : W) g, g ∈ (C.tameSplit w.val (hv w)).lift.range → ∀ x,
    kpL2RightAction δ hδ (hΔ.embedding C w g) (T x) = T x

theorem left
    {Ω : Z →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (i) w ∈ tame} {δ₀ : Δ}
    (hΔ : C.CorrectedPlaces Ω S₀ T₀ hv δ₀)
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (hu : hΔ.Units C m p f u) (hfac : letI := C.topology; kpTraceTensorFactors D C.ε.val f u)
    (w : W) (g : (E) w) (hg : g ∈ (C.tameSplit w.val (hv w)).lift.range) (y : (D).cocycle.Extension) :
    (D).restrictedTensor u ((D).localEmbedding ((i) w) (hΔ.coordinate C w g) * y) =
      (D).restrictedTensor u y := by
  let := C.topology
  have ht := hfac.2.2.2.1
  obtain ⟨x,rfl⟩ := (D).coverMap_surjective y
  change (D).restrictedTensor u ((D).coverMap (RestrictedProduct.mulSingle (D).liftedLevel
    ((i) w) (hΔ.coordinate C w g)) * _) = _
  rw [← map_mul, ht.restrictedTensor_coverMap, ht.restrictedTensor_coverMap]
  apply finprod_congr
  intro v
  rw [RestrictedProduct.mul_apply]
  by_cases hv' : v = (i) w
  · subst v
    rw [RestrictedProduct.mulSingle_eq_same, (hu w).2, hΔ.coordinate_apply C w]
    exact C.correctedCoverUnit_left w.val (hv w) _ _ g hg _
  rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hv',one_mul]

theorem fixed
    {Ω : Z →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (i) w ∈ tame} {δ₀ : Δ}
    (hΔ : C.CorrectedPlaces Ω S₀ T₀ hv δ₀)
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (hu : hΔ.Units C m p f u) (hfac : letI := C.topology; kpTraceTensorFactors D C.ε.val f u)
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (t : ℂ) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    ∀ {δ : Measure (KPAutomorphicQuotient D C.rationalLift)}
      (hδ : IsKPQuotientRightInvariant D C.rationalLift δ) [MeasurableSpace M]
      {μ₀ : Measure M} {F : M → ℂ}
      {T : Lp ℂ 2 δ →L[ℂ] Lp ℂ 2 δ},
    kpTraceTensorOperator D C.rationalLift hδ Ω C.ε.val μ₀
      (kpTraceAdelicCoverTest D C.levels C.proj (Nat.succ_ne_zero r)
        (fun a => Subtype.ext a.property) α t u) F T → hΔ.Fixed C hδ T := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  intro δ hδ _ μ₀ F T hT w g hg x
  rw [hΔ.embedding_eq C w, Function.comp_apply]
  refine hT.2.2.2.2.2 _ ?_ x
  intro y
  let a := (D).localEmbedding ((i) w) (hΔ.coordinate C w g)
  have he : (d a).2 = q a := by rw [kpTraceCoverSplit_apply]
  change kpTraceNormalizedSplit d α t ((D).restrictedTensor u) (q a * y) = _
  rw [← he,kpTraceNormalizedSplit_translate]
  have he' : (fun z => (D).restrictedTensor u (a*z)) = (D).restrictedTensor u :=
    funext (hΔ.left C hu hfac w g hg)
  rw [he']
  rfl

end CorrectedPlaces

variable [CompactSpace (AdeleQuotient K)]

/-- The ordinary class compression equals the sum of covering compressions
at the specified centre and the Satake parameters in the corrected coordinates. -/
theorem RealizesTensor.isolateCorrected [MeasurableSpace H] [MeasurableSpace M]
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
    (idx : kpTraceLinearIndex r S₀)
    (hmatch : C.MatchingWithTail S₀ m p ξ η₀ f u) (horb : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1)
    {T₀ : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (i) w ∈ tame} {δ₀ : Δ}
    (hΔ : C.CorrectedPlaces Ω S₀ T₀ hv δ₀) (hu : hΔ.Units C m p f u)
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
      let e := fun Z₀ : hΔ.traceIndex C hδ 𝓑 => fun w : W =>
        hΔ.parameter C w hδ (μt w) (ϖ w) Z₀.val
      let Z₀ := fun y : kpTraceFiber (kpTraceSatakeFamily e) idx => y.val.val
      CompressionSum 𝓑 (fun y : kpTraceCentralIndex hδ Ω Z₀ => Z₀ y.val) T 1
        (linearClassWeight A idx.val) := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro _ _ _ _ _ _ _ _ δ hδ hn hfin μG _ _ hμ G S topG tg t₂ sc ms bs μt hμt ϖ hϖ π 𝓑 hi ho hd X Y
  let j := fun w : W => hΔ.embedding C w
  let hc := fun w : W => hΔ.continuous_orbit C w δ hδ hfin
  let U := fun w : W => kpLiftOpenSubgroup ((σ₀) w) (S w)
  let hU := fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
  let F := fun w : W => kpCoverStandardTest ((σ₀) w) (μt w) (U w) (hU w) (ϖ w)
  let a := fun w : W => ⇑(hΔ.coordinate C w)
  have hm := h.matchingCorrected C hmatch horb hr hΔ hu μt ϖ hϖ
  have lc : ∀ w, LocallyCompactSpace (G w) := fun w => by
    have := LocalFieldTopology.generalLinear_locallyCompactSpace (HeightOneSpectrum.adicAbv K w.val).Completion (r+1)
    exact (S w).locallyCompactSpace
  have he (w : W) : ⇑(j w) = (D).localEmbedding ((i) w) ∘ a w := hΔ.embedding_eq C w
  have hj (w : W) : Continuous (j w) := by
    rw [he w]
    exact ((D).continuous_localEmbedding C.levels (.inl w.val)).comp
      (hΔ.coordinate_homeo C w).continuous
  obtain ⟨A,T,hA,hT,heq⟩ := h.exists_wordOperators (G := G) C
    (C.tameUnitTransfer_of_unrestricted kpUnitHeckeUnrestricted) μᵥ hf hg μt U hU F a j he hm hw hδ hn hμ hj hc
  have hfac : kpTraceTensorFactors D C.ε.val f u := by
    obtain ⟨_,_,ht',hs,_⟩ := hm []
    exact ht'.assemble C (h.averages C) hs
  have ha : kpTraceLinearFixed S₀ A := by
    refine kpTraceLinearOperator.fixed n α b ν ((ω) χ) w (f := f) ?_ hA
    exact fun v hv' => ⟨_,(hu ⟨v,hv'⟩).1⟩
  have hclass := isTraceClass_sandwich A (Cusp).orthogonalProjectionOnto (Cusp).subtypeL hA.2.1
  refine ⟨A,T,hA,hT,?_⟩
  have hfix := hΔ.fixed C hu hfac α t hδ hT
  obtain ⟨_,ht,hrange,hz,hgen,_⟩ := hT
  exact hΔ.wordIsolation C A (fun _ => 0) 0 1 ha hclass idx hδ μt ϖ hi ho hd ht hrange hgen hz hfix
    (fun l => (heq l 0).trans (one_mul _).symm)

end KPTraceCoverData
end Langlands.KazhdanPatterson
