import Langlands.Covering.KazhdanPatterson.KPTraceAuxiliaryFamily
import Langlands.Covering.KazhdanPatterson.KPTraceRemovedComparison

/-! # Operator comparison on the original auxiliary tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory NumberField IsDedekindDomain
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
set_option maxRecDepth 6500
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
open HarmonicAnalysis HarmonicAnalysis.Distribution
open NormalizedTwoCocycle.Extension (inl)
open scoped KPTracePlace
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩

/-- Compare the original traces, assuming trace existence under arbitrary
variation of the local test at the auxiliary place. -/
def UncutComparisonStatement : Prop :=
  ∀ [MeasurableSpace H] [MeasurableSpace M]
    [ms : ∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [ps : ∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (ν : Measure (Subgroup.center H)) (ρ : Measure (Subgroup.center M))
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
    (b t : ℂ) (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ) (ψ : Subgroup.center M →* ℂˣ)
    (ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ) (η : ∀ w : V, Subgroup.center (B w) →* ℂˣ)
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure],
    C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η → C.kpTraceTameUnitTransfer →
    ∀ (S : Finset V) (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ),
    C.MatchedTensor m p ξ η S f u →
    ∀ (v k : Global.FinitePlace K) (d : C.Component v) (a e : ℝ≥0) (x : (C.tracePlace d).Test),
    Sum.inl v ∈ S → (C.tracePlace d).IntegralPair x →
    f (.inl v) = C.selectedLinear d a x → u (.inl v) = C.selectedCover d e x →
    (∀ U : Set (C.tracePlace d).Lin, ∀ hU : (C.tracePlace d).Removal U,
      @SelectedAt K _ _ n r _ hζ c C v d (ms (.inl v)) (ps (.inl v))
        (m (.inl v)) (p (.inl v)) (ξ (.inl v)) (η (.inl v)) a e False (hU.cut x)) →
    (∀ g, f (.inl k) g ≠ 0 → IsRegularSemisimple (g ^ n)) →
    (∀ y, u (.inl k) y ≠ 0 → IsRegularSemisimple y.right) →
    ∀ (w : Subgroup.center H → ℂ) (z : Subgroup.center M → ℂ), C.Cutoffs w z →
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    letI := kpTraceNormOneRational_discrete K (r+1)
    letI := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj (Nat.succ_ne_zero r)
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))] [∀ w, (p w).IsHaarMeasure]
      [BorelSpace M] [BorelSpace H] [ν.IsHaarMeasure] [ρ.IsHaarMeasure]
      (μ : Measure M) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      (μ₀ : Measure H) [μ₀.IsHaarMeasure] [μ₀.IsMulRightInvariant],
    μ.map P = μ₀ →
    let Ltr := fun f' l => kpTraceOperatorTrace Δ μ₀
      (kpTraceCutoffAverage (Subgroup.center H).subtype ((ω) χ) ν w
        (kpTraceAdelicLinearTest (Nat.succ_ne_zero r) n α b f')) l
    let Rtr := fun u' y => kpTraceOperatorTrace Γ μ
      (kpTraceCutoffAverage (Subgroup.center M).subtype ψ ρ z
        (kpTraceAdelicCoverTest D C.levels C.proj (Nat.succ_ne_zero r)
          (fun a => Subtype.ext a.property) α t u')) y
    (∀ g, ∃ l, Ltr (C.varyLinear d a f g) l) → (∀ k, ∃ y, Rtr (C.varyCover d e u k) y) →
    ∀ l y, Ltr f l → Rtr u y → y = l

set_option maxHeartbeats 4200000 in
theorem uncutComparison : C.UncutComparisonStatement := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  let := kpTraceNormOneRational_discrete K (r+1)
  let := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj (Nat.succ_ne_zero r)
  intro _ _ ms ps α _ ν ρ m p b t χ Ω ψ ξ η _ _ h hu S f u htest v k d a e x hv hx hf hc hsel hk hk'
    w z hw _ _ _ _ _ _ μ _ _ μ₀ _ _ hμ Ltr Rtr htL htR l y hl hy
  have hfac := htest.1.assemble C (h.averages C) htest.2.1
  obtain ⟨U,hU,_,_,_,hcomp⟩ := C.removedComparison α ν ρ m p b t χ Ω ψ ξ η h hu S f u htest
    v k d a e x hv hx hf hc hsel hk hk' w z hw μ μ₀ hμ
  obtain ⟨_,_,_,_,_,_,h₂,hsc,_,hlc,_,_,_,htm,hkm,hsm⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  let : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : T2Space H := Topology.IsEmbedding.subtypeVal.t2Space
  obtain ⟨hL,hR⟩ := C.auxiliaryFamily d a e hfac
  obtain ⟨T₁,h₁,htr₁⟩ := kpTraceSplitDistribution
    (kpTraceNormSplit (K := K) (Nat.succ_ne_zero r)).symm α b ν Δ μ₀ hL (h.rational C).1.1 hw.1 htL
  obtain ⟨T₂,h₂',htr₂⟩ := kpTraceSplitDistribution
    (kpTraceCoverSplit D C.levels C.proj (Nat.succ_ne_zero r) (fun a => Subtype.ext a.property))
    α t ρ Γ μ hR h.2.1 hw.2 htR
  obtain ⟨hrL,hrR⟩ := KPTracePlace.removalDistribution r n c (C.tracePlace d) hU x hx.2.2.1 hx.2.2.2.1
  have hself : C.varyLinear d a f x.1 = f := by
    change Function.update f (.inl v) (C.selectedLinear d a x) = f
    rw [← hf, Function.update_eq_self]
  have hself' : C.varyCover d e u x.2 = u := by
    change Function.update u (.inl v) (C.selectedCover d e x) = u
    rw [← hc, Function.update_eq_self]
  have ht₁ (g) : Ltr (C.varyLinear d a f g) l ↔ T₁ g = l := htr₁ g l
  let J := antiGenuineProjection (inl (C.tracePlace d).G) (C.tracePlace d).ε.val
  have ht₂ (g) : Rtr (C.varyCover d e u g) y ↔ T₂ (J g) = y := by
    rw [← C.varyCover_projected d e u g]
    exact htr₂ (J g) y
  apply hcomp l y
  · apply (ht₁ (hU.cut x).1).mpr
    rw [hrL T₁ h₁, ← ht₁, hself]
    exact hl
  · apply (ht₂ (hU.cut x).2).mpr
    exact (hrR T₂ h₂').trans ((ht₂ x.2).mp (by rw [hself']; exact hy))

end KPTraceCoverData
end Langlands.KazhdanPatterson
