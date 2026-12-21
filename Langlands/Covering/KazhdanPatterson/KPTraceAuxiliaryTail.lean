import Langlands.Covering.KazhdanPatterson.KPTraceAuxiliaryIsolation
import Langlands.Covering.KazhdanPatterson.KPTraceCorrectedFixed

/-! # Auxiliary isolation in corrected coordinates at the outside places -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000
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

/-- Only ordinary unramifiedness is imposed at all outside places. Both
unit conditions hold away from a possibly larger exceptional set. -/
def AuxiliaryTail (S₀ : Finset (Global.FinitePlace K)) [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
    (ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ) (η : ∀ w : V, Subgroup.center (B w) →* ℂˣ)
    (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ) : Prop :=
  let g := fun w => centerAverage (m w) (ξ w) (f w)
  let k := fun w => centerAverage (p w) (η w) (u w)
  (∃ S, (∀ v ∈ S₀, Sum.inl v ∈ S) ∧ C.TameOutside m p ξ η S f u ∧ ∀ w ∈ S, C.LocalTest w (f w) (u w)) ∧
  (∀ w : {v // v ∉ S₀}, ∀ z, z.val ∈ GeneralLinearGroup.integralSubgroup (Fin (r+1))
    (kpNumberFieldIntegralRings (.inl w.val)) → ξ (.inl w.val) z = 1) ∧
  (∀ v ∈ S₀, kpTraceFiniteMatch C v (g (.inl v)) (k (.inl v))) ∧ kpTraceInfiniteMatch C g k


section Words
local notation "A" => Fin (r+2) × Bool
variable {G : {v // v ∉ S₀} → Type} [∀ w, Group (G w)] [∀ w, TopologicalSpace (G w)]
  [∀ w, IsTopologicalGroup (G w)] [∀ w, MeasurableSpace (G w)] [∀ w, BorelSpace (G w)]
  [∀ w, SecondCountableTopology (G w)] [∀ w, T2Space (G w)] [∀ w, LocallyCompactSpace (G w)]
  (ν : ∀ w, Measure (G w)) [∀ w, (ν w).IsHaarMeasure]
  (U : ∀ w, OpenSubgroup (G w)) (hU : ∀ w, IsCompact (U w : Set (G w)))
  (F : ∀ w, Fin (r+2) → Hecke.HeckeAlgebra.Corner (ν w) (U w) (hU w))
  (a : ∀ w : {v // v ∉ S₀}, G w → (C.datum.localCocycle (.inl w.val)).Extension)
theorem AuxiliaryTail.words [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (htest : C.AuxiliaryTail S₀ m p ξ η f u) (h : C.TensorAverages m p ξ η)
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure] :
    letI := C.topology
    letI := C.group
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))] [∀ w, (p w).IsHaarMeasure],
    let g := fun w => centerAverage (m w) (ξ w) (f w)
    let k := fun w => centerAverage (p w) (η w) (u w)
    (∀ w : W, Continuous (η ((i) w))) →
    (∀ w, Continuous (a w)) →
    (∀ w : W, C.WordMatch ν U hU F a w (g ((i) w)) (k ((i) w))) →
    ∀ l : List (W × A), C.MatchedOutside S₀ m p ξ η (kpTraceLinearInsert l f)
      (kpTraceCoverInsert ν U hU D F i a l u) := by
  let := C.topology
  let := C.group
  intro _ _ g k hη ha hw l
  obtain ⟨⟨S,hbase,ht,hs⟩,hξ,hfin,hinf⟩ := htest
  let R : Finset V := (l.map (fun t => (i) t.1)).toFinset
  let f' := kpTraceLinearInsert l f
  let u' := kpTraceCoverInsert ν U hU D F i a l u
  have mem (w : V) (hR : w ∈ R) : ∃ y : W, (i) y = w := by
    obtain ⟨t,_,ht'⟩ := List.mem_map.mp (List.mem_toFinset.mp hR)
    exact ⟨t.1,ht'⟩
  have base (y : Global.FinitePlace K) (hy : y ∈ S₀) : Sum.inl y ∉ R := by
    intro hr
    obtain ⟨z,hz'⟩ := mem _ hr
    exact z.property ((Sum.inl.inj hz').symm ▸ hy)
  have away (w : V) (hR : w ∉ R) : f' w = f w ∧ u' w = u w := by
    have hn : ∀ t ∈ l, w ≠ (i) t.1 := fun t htl e => hR
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,htl,e.symm⟩))
    unfold f' u' kpTraceLinearInsert kpTraceCoverInsert
    exact ⟨kpTraceInsertWordAt.away _ _ _ _ l f w hn,kpTraceInsertWordAt.away _ _ _ _ l u w hn⟩
  have atw (w : W) := C.wordFactors_continuous ν U hU F a w l (m ((i) w)) (p ((i) w))
    (hξ w) (hw w) (hη w) (ha w) (ht.assemble C h hs)
  refine ⟨S ∪ R,fun v hv => Finset.mem_union_left _ (hbase v hv),?_,?_,?_,?_⟩
  · intro w hn
    have heq := away w (fun hr => hn (Finset.mem_union_right _ hr))
    change _ ∧ _ ∧ _ ∧ f' w = _ ∧ u' w = _
    rw [heq.1,heq.2]
    exact ht w (fun hh => hn (Finset.mem_union_left _ hh))
  · intro w hu
    by_cases hr : w ∈ R
    · obtain ⟨y,rfl⟩ := mem w hr
      exact (atw y).1
    have heq := away w hr
    change C.LocalTest w (f' w) (u' w)
    rw [heq.1,heq.2]
    exact hs w ((Finset.mem_union.mp hu).resolve_right hr)
  · intro y _
    by_cases hh : y ∈ S₀
    · have heq := away _ (base y hh)
      dsimp only
      rw [show kpTraceLinearInsert l f _ = _ from heq.1,show kpTraceCoverInsert ν U hU D F i a l u _ = _ from heq.2]
      exact hfin _ hh
    exact (atw ⟨y,hh⟩).2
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

local notation "E" => fun w : W => ((σ₀) w).Extension
local notation "Δ" => ∀ w : W, (E) w →* rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion
local notation "tame" => kpNumberFieldTamePlaces (K := K) n

/-- Transfer all spherical words using the corrected embeddings, with
regular support and the auxiliary conditions handled separately. -/
theorem RealizesTensor.auxiliaryWords [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η₀ : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    (h : C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η₀)
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure]
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (hmatch : C.AuxiliaryTail S₀ m p ξ η₀ f u) (ho : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1)
    {T : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (i) w ∈ tame} {δ : Δ}
    (hδ : C.CorrectedPlaces Ω S₀ T hv δ) (hu : hδ.Units C m p f u) :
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
    let a := fun w : W => ⇑(hδ.coordinate C w)
    (∀ l : List Letter, C.MatchedOutside S₀ m p ξ η₀ (kpTraceLinearInsert l f)
      (kpTraceCoverInsert (G := G) μt U hU D F i a l u)) := by
  let := C.topology
  let := C.group
  intro _ _ G S topG tg t₂ sc ms bs μt hμt ϖ hϖ U hU F a
  have lc : ∀ w, LocallyCompactSpace (G w) := fun w => by
    have := LocalFieldTopology.generalLinear_locallyCompactSpace (HeightOneSpectrum.adicAbv K w.val).Completion (r+1)
    exact (S w).locallyCompactSpace
  let := (D).adelicTopology
  refine AuxiliaryTail.words C (G := G) μt U hU F a hmatch (h.averages C) ?_ ?_ ?_
  · exact fun w => C.continuous_restrictedCentre w.val Ω _ (h.2.2.2.2.1 w.val) h.1.2.1
  · exact fun w => (hδ.coordinate_homeo C w).continuous
  · intro w l
    obtain ⟨ht₂,hlc,hsc⟩ := kpTrace_place_topology K (r+1) ((i) w)
    obtain ⟨ht₂',hlc',hsc'⟩ := kpTrace_local_cover_topology ((D).localCocycle ((i) w)) (C.proj _)
    have hp := @correctedSphericalPair K _ _ n r _ hζ c C w.val (hv w)
      (inferInstanceAs (MeasurableSpace (Subgroup.center ((L) ((i) w)))))
      (inferInstanceAs (BorelSpace (Subgroup.center ((L) ((i) w))))) _
      (m ((i) w)) (p ((i) w)) (inferInstanceAs (m ((i) w)).IsHaarMeasure)
      ht₂' hlc' hsc' _ _ χ Ω h.1 (ξ ((i) w)) (η₀ ((i) w)) (h.2.2.2.1 w.val) (h.2.2.2.2.1 w.val)
      (hmatch.2.1 w) _ (hδ.2.2 w).1
    have hw := @correctedWordMatch K _ _ n r _ hζ c C w.val (hv w) _ (hδ.2.2 w).1.preserves ho hr
      (topG w) (tg w) (t₂ w) (ms w) (bs w) (μt w) (hμt w) (U w) (hU w) rfl (ϖ w) (hϖ w) _ _ hp l
    dsimp only
    erw [(hu w).1,(hu w).2]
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

variable [CompactSpace (AdeleQuotient K)]

/-- The ordinary class compression equals the sum of covering compressions
at the specified centre and the Satake parameters in the corrected coordinates. -/
theorem RealizesTensor.isolateAuxiliary [MeasurableSpace H] [MeasurableSpace M]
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
    (haux : C.AuxiliaryConditions S₀ μᵥ m p ξ η₀ f u)
    (idx : kpTraceLinearIndex r S₀)
    (hmatch : C.AuxiliaryTail S₀ m p ξ η₀ f u) (horb : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1)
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
    δ ≠ 0 → ∀ [IsFiniteMeasure δ] {μG : Measure M} [μG.IsHaarMeasure] [μG.IsMulRightInvariant],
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
  have hm := h.auxiliaryWords C hmatch horb hr hΔ hu μt ϖ hϖ
  have lc : ∀ w, LocallyCompactSpace (G w) := fun w => by
    have := LocalFieldTopology.generalLinear_locallyCompactSpace (HeightOneSpectrum.adicAbv K w.val).Completion (r+1)
    exact (S w).locallyCompactSpace
  have he (w : W) : ⇑(j w) = (D).localEmbedding ((i) w) ∘ a w := hΔ.embedding_eq C w
  have hj (w : W) : Continuous (j w) := by
    rw [he w]
    exact ((D).continuous_localEmbedding C.levels (.inl w.val)).comp
      (hΔ.coordinate_homeo C w).continuous
  obtain ⟨A,T,hA,hT,heq⟩ := C.auxiliaryWordOperators (G := G) h
    (C.tameUnitTransfer_of_unrestricted kpUnitHeckeUnrestricted) μᵥ haux μt U hU F a j he hm hw hδ hn hμ hj hc
  have hfac : kpTraceTensorFactors D C.ε.val f u := by
    obtain ⟨_,_,ht',hs⟩ := hmatch.1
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
