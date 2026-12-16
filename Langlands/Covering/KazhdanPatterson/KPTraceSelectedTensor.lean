import Langlands.Covering.KazhdanPatterson.KPTraceSelectedTest

/-! # Isolation for tensors with two distinguished finite factors -/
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
open kpTraceCentreCoordinates
section Factors

/-- Local data for a single ordered pair of tensors with prescribed finite set,
supercuspidal place and elliptic place. -/
def SelectedTensor (S₀ : Finset (Global.FinitePlace K)) (v₀ v₁ : Global.FinitePlace K)
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))] [∀ w : V, MeasurableSpace (B w)]
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
    (ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ) (η : ∀ w : V, Subgroup.center (B w) →* ℂˣ)
    (μᵥ : ∀ w : V, Measure (B w)) (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ) : Prop :=
  letI := C.topology
  let g := fun w => centerAverage (m w) (ξ w) (f w)
  let k := fun w => centerAverage (p w) (η w) (u w)
  v₀ ∈ S₀ ∧ v₁ ∈ S₀ ∧
  C.TameOutside m p ξ η (S₀.disjSum Finset.univ) f u ∧
  (∀ v ∈ S₀, C.SelectedTest v (v = v₀) (v = v₁)
    (f (.inl v)) (g (.inl v)) (u (.inl v)) (k (.inl v))) ∧
  (∀ w : NumberField.InfinitePlace K, C.LocalTest (.inr w) (f (.inr w)) (u (.inr w))) ∧
  kpTraceInfiniteMatch C g k ∧ kpTraceLinearArchSmooth f ∧ kpTraceArchConvolution D μᵥ C.ε.val u

private theorem constant_scale {X : Type} [TopologicalSpace X] {f : X → ℂ} (a : ℂ)
    (hf : IsLocallyConstant f) : IsLocallyConstant (a • f) := hf.comp (fun x => a * x)

theorem SelectedTensor.assemble {S₀ : Finset (Global.FinitePlace K)} {v₀ v₁ : Global.FinitePlace K}
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))] [∀ w : V, MeasurableSpace (B w)]
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    {μᵥ : ∀ w : V, Measure (B w)} {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (h : C.SelectedTensor S₀ v₀ v₁ m p ξ η μᵥ f u) :
    C.MatchingAt S₀ m p ξ η f u ∧ kpTraceLinearRegularity f ∧ C.CoverRegularity μᵥ u := by
  let := C.topology
  let := C.group
  obtain ⟨h₀,h₁,ht,hs,hi,hm,hl,hc⟩ := h
  obtain ⟨ha,hb⟩ := (hs v₀ h₀).2.2.2.2.1 rfl
  obtain ⟨hf,hu,hz⟩ := (hs v₁ h₁).2.2.2.2.2 rfl
  have he (v : Global.FinitePlace K) (hv : v ∉ S₀) :
      Sum.inl v ∉ S₀.disjSum (Finset.univ : Finset (NumberField.InfinitePlace K)) :=
    fun hx => hv (Finset.inl_mem_disjSum.mp hx)
  have hlc (v : Global.FinitePlace K) : IsLocallyConstant (f (.inl v)) ∧ IsLocallyConstant (u (.inl v)) := by
    by_cases h : v ∈ S₀
    · exact ⟨(hs v h).2.1,(hs v h).2.2.1⟩
    obtain ⟨hv,_,_,hL,hU⟩ := ht _ (he v h)
    rw [hL,hU]
    exact ⟨constant_scale _ (kpTraceLinearTailUnit_test (r := r+1) v).1,
      constant_scale _ (C.tameUnit_test v hv).1⟩
  refine ⟨?_,⟨hl,fun v => (hlc v).1,v₀,ha⟩,?_⟩
  · refine ⟨_,fun w => he _ w.property,ht,?_,⟨v₁,h₁,?_,hm,⟨v₁,hz⟩,hf,hu⟩,v₁,h₁,hz⟩
    · rintro (v|w) hv
      · exact (hs v (Finset.inl_mem_disjSum.mp hv)).1
      · exact hi w
    · exact fun v hv => (hs v (Finset.inl_mem_disjSum.mp hv)).2.2.2.1
  · exact ⟨fun v => (hlc v).2,hc,v₀,hb⟩
end Factors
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
open Langlands.Correspondence Langlands.Unramified CompletionPadic KPSphericalCuspidalFamily
variable [CompactSpace (AdeleQuotient K)]
private local instance (w : W) : Semiring (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance
private local instance (w : W) : Algebra ℂ (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
open GeneralLinear.Iwasawa (IsUniformizingElement)

/-- Under spherical orbital transfer, isolate the central Satake fibre for the two selected tests. -/
theorem RealizesTensor.isolateSelected [MeasurableSpace H] [MeasurableSpace M]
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
    {v₀ v₁ : Global.FinitePlace K} (hs : C.SelectedTensor S₀ v₀ v₁ m p ξ η₀ μᵥ f u)
    (htransfer : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1)
    (idx : kpTraceLinearIndex r S₀)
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
        (linearClassWeight A idx.val) := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro _ _ _ _ _ _ _ _ δ hδ hn hfin μG _ _ hμ G S topG tg t₂ sc ms bs μt hμt ϖ hϖ
    π 𝓑 hi ho hd
  obtain ⟨hm,hl,hc⟩ := hs.assemble C
  have hwds := h.matchingWords C hm htransfer hr hv μt ϖ hϖ
  obtain ⟨R,hR,ht,_⟩ := hm
  exact h.isolate C μᵥ hl hc idx hR ht hv hw hδ hn hμ μt ϖ hwds hi ho hd

end KPTraceCoverData
end Langlands.KazhdanPatterson
