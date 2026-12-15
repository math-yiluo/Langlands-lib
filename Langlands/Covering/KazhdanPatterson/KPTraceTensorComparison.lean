import Langlands.Covering.KazhdanPatterson.KPTraceTensorCutoffs
import Langlands.Covering.KazhdanPatterson.KPTraceTensorSupportAt

/-! # Operator trace comparison for restricted tensors -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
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

/-- Local conditions on the averages and elliptic support of both inputs at `v`. -/
def LocalMatching (S : Finset V) (v : HeightOneSpectrum (𝓞 K))
    (f a : ∀ w : V, (L) w → ℂ) (u g : ∀ w : V, B w → ℂ) : Prop :=
  letI := C.topology
  letI := C.group
  (∀ x, Sum.inl x ∈ S → kpTraceFiniteMatch C x (a (.inl x)) (g (.inl x))) ∧
  kpTraceInfiniteMatch C a g ∧
  (∃ x : HeightOneSpectrum (𝓞 K), kpTraceExceptionalZero
    (F := (NumberField.HeightOneSpectrum.adicAbv K x).Completion) K n (a (.inl x))) ∧
  (∀ x, f (.inl v) x ≠ 0 → IsRegularElliptic x) ∧
  (∀ y, u (.inl v) y ≠ 0 → IsRegularElliptic y.right)

/-- Local comparison of the factors implies equality of the operator traces
of the two cutoff averages, provided these traces exist. -/
theorem RealizesTensor.compare [MeasurableSpace H] [MeasurableSpace M]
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
    {v : HeightOneSpectrum (𝓞 K)}
    (hm : C.LocalMatching S v f (fun w => centerAverage (m w) (ξ w) (f w)) u
      (fun w => centerAverage (p w) (η w) (u w)))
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
    let F := kpTraceAdelicLinearTest (Nat.succ_ne_zero r) n α b f
    let U := kpTraceAdelicCoverTest D C.levels C.proj (Nat.succ_ne_zero r)
      (fun a => Subtype.ext a.property) α t u
    ∀ {l y : ℂ},
    kpTraceOperatorTrace Δ μ₀ (kpTraceCutoffAverage (Subgroup.center H).subtype ((ω) χ) ν w F) l →
    kpTraceOperatorTrace Γ μ (kpTraceCutoffAverage (Subgroup.center M).subtype ψ ρ z U) y → y = l := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  let := kpTraceNormOneRational_discrete K (r+1)
  let := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj (Nat.succ_ne_zero r)
  intro _ _ _ _ _ _ μ _ _ μ₀ _ _ hμ F U l y hl hy
  obtain ⟨hfin,hinf,hzero,hf,hg⟩ := hm
  have hmatch := h.matched C hu ht hs hfin hinf hzero
  obtain ⟨hφ,hψ⟩ := h.rational C
  have hfac : kpTraceTensorFactors D C.ε.val f u := ht.assemble C (h.averages C) hs
  have hsup := kpTraceTensorFactors.supportAt D (Nat.succ_ne_zero r) v C.levels C.proj
    (fun a => Subtype.ext a.property) hfac α b t
  obtain ⟨he,he'⟩ := hsup.elliptic D (Nat.succ_ne_zero r) v hf hg
  exact hw.compare C v hμ hφ hψ hmatch he he' hl hy

end KPTraceCoverData
end Langlands.KazhdanPatterson
