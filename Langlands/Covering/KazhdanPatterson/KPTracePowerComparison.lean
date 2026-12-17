import Langlands.Covering.KazhdanPatterson.KPTracePowerSupport
import Langlands.Covering.KazhdanPatterson.KPTraceTensorComparison

/-! # Comparing factored tests with elliptic rational powers -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global GroupScheme KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (inl)
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

section Operators
variable {K : Type} [Field K] [NumberField K] {r : ℕ}
variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)
set_option quotPrecheck false
local notation "G" => AdelicGL K r
local notation "H" => AdelicGL.determinantNormOne K r
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "D" => C.datum
local notation "σ" => C.rationalLift
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor

local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)

set_option maxHeartbeats 1200000 in
/-- The geometric comparison with global support of regular elliptic powers.
All exceptional linear orbits are excluded from the outset. -/
def KPTraceCoverData.PowerOperatorComparison (hr : 0 < r)
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] : Prop :=
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    letI := kpTraceNormOneRational_discrete K r
    letI := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj hr.ne'
    ∀ [MeasurableSpace M] [BorelSpace M] [MeasurableSpace H] [BorelSpace H]
      {μ : Measure M} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      {ν : Measure H} [ν.IsHaarMeasure] [ν.IsMulRightInvariant],
      μ.map (kpSplitCentreQuotientProjection D hr.ne') = ν →
      ∀ (s : KPTraceCentralTest Δ) (t : KPTraceCentralTest Γ) {l b : ℂ},
      kpTracePowerSupport R n s.f → kpTracePowerSupport ((q).comp σ) 1 t.f →
      kpTraceOperatorTrace Δ ν s.cut l → kpTraceOperatorTrace Γ μ t.cut b →
      kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε t.f →
      ∀ (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, ((D).localCocycle w).Extension → ℂ),
        kpTraceFactoredPair D hr.ne' C.ε.val f u s.full t.full →
        (∀ v, kpTraceFiniteMatch C v (f (.inl v)) (u (.inl v))) → kpTraceInfiniteMatch C f u → b = l

set_option maxHeartbeats 2500000 in
theorem KPTraceCoverData.powerOperatorComparison (hr : 0 < r)
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] :
    C.PowerOperatorComparison hr := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  let := kpTraceNormOneRational_discrete K r
  let := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj hr.ne'
  intro _ _ _ _ μ _ _ ν _ _ hm s t l b hs ht hL hB ha f u hf hfin hinf
  have hA (a : rootsOfUnity n K) : a ^ n = 1 := Subtype.ext a.property
  obtain ⟨hsc,hlc⟩ := kpSplitCentreQuotient_countable_lc D C.levels C.proj
  let := kpSplitCentreQuotient_t2Space D C.levels C.proj hr.ne' hA
  have hq := kpSplitCentreQuotientProjection_isOpenQuotientMap D C.levels C.proj hr.ne'
  let := hq.locallyCompactSpace
  let := _root_.Topology.IsOpenQuotientMap.secondCountableTopology hq
  let : T2Space H :=
    (GeneralLinearGroupPoints.normOneAdelicHomeomorph K r).symm.toHomeomorph.isEmbedding.t2Space
  have hl : kpTraceCentralTrace Δ R ν s l := ⟨hs.cut (s := s), hL⟩
  have hb : kpTraceCentralTrace Γ ((q).comp σ) μ t b := ⟨ht.cut (s := t), hB⟩
  have hS := WeilHilbertSymbol.kpTraceRationalCentralScalars_eq hζ c C.hc C.ρ C.hJ C.s C.hs
    C.hcoeff hr σ hσ
  refine kpTrace_finite_comparison D σ hσ hr C.levels C.proj hA hζ C.ε hS ?_ hm s t ?_ ?_ ha ?_ ?_
  · intro x hx
    have he := WeilHilbertSymbol.good_rational_iff_central_mul_pow hζ c C.hc C.ρ C.hJ C.s C.hs
      C.hcoeff kpGoodRegularSupport hr σ hσ x hx
    rw [hS] at he
    exact he.mp
  · refine hl.expansion kpTraceNormOneEmbedding_injective kpTraceNormOneEmbedding_range
      (H).subtype continuous_subtype_val (fun _ => rfl) ?_
    intro x hx
    exact ⟨adelicRegularCentralizerCompactQuotient K r x hx.2 hx.1,
      isClosed_normOneRationalConjugacyOrbit K r hr.ne' x hx.1 (R x) rfl⟩
  · exact hb.expansion (kpTraceSplitEmbedding_injective D σ hσ hr.ne') (kpTraceSplitEmbedding_range D σ)
      ((H).subtype.comp (kpSplitCentreQuotientProjection D hr.ne'))
      (continuous_subtype_val.comp hq.continuous) (kpSplitCentreQuotientProjection_rational D σ hσ hr.ne')
      (kpSplitCentreRational_compact_closed D σ hσ C.levels C.proj hr.ne' hA)
  · intro x _ hn d
    exact hs.orbital_zero (s := s) hn d.orbital
  · exact kpTrace_star_orbit_comparison C f u hr.ne' hf hfin hinf
end Operators

open _root_.MeasureTheory.Measure Filter NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical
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
set_option maxRecDepth 3500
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
local notation "R" => kpTraceNormOneEmbedding K (r+1)

set_option maxHeartbeats 2500000 in
/-- Tensor form of the comparison. The local matching hypotheses concern the
central averages. Only the support of rational orbits modulo central translates
is restricted, allowing a split regular factor at a separate place. -/
theorem RealizesTensor.comparePower [MeasurableSpace H] [MeasurableSpace M]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    (h : C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η)
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure]
    (hu : C.kpTraceTameUnitTransfer) {S : Finset V}
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (ht : C.TameOutside m p ξ η S f u) (hs : ∀ w ∈ S, C.LocalTest w (f w) (u w))
    {w : Subgroup.center H → ℂ} {z : Subgroup.center M → ℂ} (hw : C.Cutoffs w z) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    letI := kpTraceNormOneRational_discrete K (r+1)
    letI := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj (Nat.succ_ne_zero r)
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))] [∀ w, (p w).IsHaarMeasure]
      [BorelSpace M] [BorelSpace H] [ν.IsHaarMeasure] [ρ.IsHaarMeasure]
      {μ : Measure M} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      {μ₀ : Measure H} [μ₀.IsHaarMeasure] [μ₀.IsMulRightInvariant],
    μ.map P = μ₀ →
    let a := fun w => centerAverage (m w) (ξ w) (f w)
    let g := fun w => centerAverage (p w) (η w) (u w)
    (∀ v, Sum.inl v ∈ S → kpTraceFiniteMatch C v (a (.inl v)) (g (.inl v))) →
    kpTraceInfiniteMatch C a g →
    let F := kpTraceAdelicLinearTest (Nat.succ_ne_zero r) n α b f
    let U := kpTraceAdelicCoverTest D C.levels C.proj (Nat.succ_ne_zero r)
      (fun a => Subtype.ext a.property) α t u
    kpTracePowerSupport R n F → kpTracePowerSupport ((q).comp σ) 1 U →
    ∀ {l y : ℂ},
    kpTraceOperatorTrace Δ μ₀ (kpTraceCutoffAverage (Subgroup.center H).subtype ((ω) χ) ν w F) l →
    kpTraceOperatorTrace Γ μ (kpTraceCutoffAverage (Subgroup.center M).subtype ψ ρ z U) y → y = l := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  let := kpTraceNormOneRational_discrete K (r+1)
  let := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj (Nat.succ_ne_zero r)
  intro _ _ _ _ _ _ μ _ _ μ₀ _ _ hμ a g hfin hinf F U hF hU l y hl hy
  obtain ⟨hφ,hψ⟩ := h.rational C
  have hfac : kpTraceTensorFactors D C.ε.val f u := ht.assemble C (h.averages C) hs
  obtain ⟨hc,_,_,hξ,hη,hr⟩ := h
  obtain ⟨hf,hfc,hu',huc,hε,hpair⟩ := hr f u hfac
  obtain ⟨_,_,_,_,_,_,hg,hg',hg'',_⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  refine C.powerOperatorComparison (Nat.succ_pos r) hμ
    (hφ.test ν hw.1 hf hfc) (hψ.test ρ hw.2 hu' huc) hF hU hl hy hε a g hpair ?_ hinf
  intro v
  by_cases hv : Sum.inl v ∈ S
  · exact hfin v hv
  obtain ⟨hw,hl,hb,hf,hg⟩ := ht _ hv
  obtain ⟨ht₂,hlc,hsc⟩ := kpTrace_place_topology K (r+1) (.inl v)
  obtain ⟨ht₂',hlc',hsc'⟩ := kpTrace_local_cover_topology ((D).localCocycle (.inl v)) (C.proj _)
  dsimp only [a,g]
  rw [hf,hg]
  exact (@scaledUnitMatch K _ _ n r _ hζ c C v hu hw
    (inferInstanceAs (MeasurableSpace (Subgroup.center ((L) (.inl v)))))
    (inferInstanceAs (BorelSpace (Subgroup.center ((L) (.inl v))))) _
    (m (.inl v)) (p (.inl v)) (inferInstanceAs (m (.inl v)).IsHaarMeasure)
    ht₂' hlc' hsc' _ _ χ Ω hc
    (ξ (.inl v)) (η (.inl v)) (hξ v) (hη v) hl hb).2.2.2.2

end KPTraceCoverData

end Langlands.KazhdanPatterson
