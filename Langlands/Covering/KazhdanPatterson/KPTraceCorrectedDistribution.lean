import Langlands.Covering.KazhdanPatterson.KPTraceBlockScale

/-! # Distribution formula on the corrected discrete index -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.IsotypicTrace Langlands.UnitaryOccurrence Langlands.HarmonicAnalysis
open Langlands.TraceFormula.RestrictedTensor kpTraceCentreCoordinates
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction
open Langlands.Automorphic Langlands.TraceFormula
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)

local notation "D" => C.datum
local notation "Y" => KTheory.NumberFieldPlace K
local notation "B" => fun i => NormalizedTwoCocycle.Extension ((D).localCocycle i)
local notation "L" => fun i => GeneralLinear (r+1) (KTheory.placeCompletion K i)
local notation "P" => ∀ i : ↥(kpArchimedeanPlaces K), (B) i.val
local notation "σ" => C.rationalLift
local notation "Q" => KPAutomorphicQuotient D σ
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
private local instance splitBorel : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "S" => kpArchimedeanPlaces K
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "d₀" => kpTraceCoverSplit D C.levels C.proj (Nat.succ_ne_zero r)
  (fun a => Subtype.ext a.property)

variable {V : Finset (Global.FinitePlace K)}
local notation "E" => fun z : V => (kpFinitePlaceTwistedCocycle hζ z.val c C.hc C.ρ).Extension
local notation "i₀" => fun w : Global.FinitePlace K => (Sum.inl w : KTheory.NumberFieldPlace K)

namespace CorrectedPlaces
variable {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)}
  {hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n}
  {δ : ∀ w : {v // v ∉ V}, (kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ).Extension →*
    rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion}
  (hδ : C.CorrectedPlaces Ω V T₀ hv δ)
  [∀ i : KTheory.NumberFieldPlace K, MeasurableSpace (Subgroup.center (GeneralLinear (r+1) (KTheory.placeCompletion K i)))]
  [∀ i : KTheory.NumberFieldPlace K, MeasurableSpace (Subgroup.center (C.datum.localCocycle i).Extension)]
  [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [Fintype ↥(kpArchimedeanPlaces K)]
  [MeasurableSpace (∀ i : ↥(kpArchimedeanPlaces K), (C.datum.localCocycle i.val).Extension)]
  [∀ z : V, TopologicalSpace (kpFinitePlaceTwistedCocycle hζ z.val c C.hc C.ρ).Extension]
  [∀ z : V, IsTopologicalGroup (kpFinitePlaceTwistedCocycle hζ z.val c C.hc C.ρ).Extension]
  [∀ z : V, T2Space (kpFinitePlaceTwistedCocycle hζ z.val c C.hc C.ρ).Extension]
  [∀ z : V, LocallyCompactSpace (kpFinitePlaceTwistedCocycle hζ z.val c C.hc C.ρ).Extension]
  [∀ z : V, TotallyDisconnectedSpace (kpFinitePlaceTwistedCocycle hζ z.val c C.hc C.ρ).Extension]
  [∀ z : V, MeasurableSpace (kpFinitePlaceTwistedCocycle hζ z.val c C.hc C.ρ).Extension]
  [∀ z : V, BorelSpace (kpFinitePlaceTwistedCocycle hζ z.val c C.hc C.ρ).Extension]

private local instance (y : Global.FinitePlace K) :
    Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K y).Completion) := Fintype.ofFinite _

/-- The weight formula with selected tests before projection and a fixed
scale for the entire corrected index with central character `Ω`. -/
def WeightFormula (m₀ : Measure ℝ≥0ˣ) (t : ℂ) (dg : Measure M) (ρ : Measure (Subgroup.center M))
    (ψ : Subgroup.center M →* ℂˣ) (z : Subgroup.center M → ℂ) (α : Measure (P))
    (m : ∀ i : Y, Measure (Subgroup.center ((L) i))) (p : ∀ i : Y, Measure (Subgroup.center ((B) i)))
    (μ : ∀ y, Measure ((E) y)) [∀ y, (μ y).IsHaarMeasure] (b : V → ℝ≥0) (s : ℂ) : Prop :=
  letI := C.topology
  letI := C.group
  letI := (D).adelicTopology
  letI := (D).adelic_isTopologicalGroup C.levels
  ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant D σ ν) [IsFiniteMeasure ν]
    {A : Set (Submodule ℂ (Lp ℂ 2 ν))} (X : hδ.traceIndex C hν A), HasKPCentralAction ν hν Ω X.val →
  ∀ {f : ∀ i, (L) i → ℂ} {F : ∀ i, (B) i → ℂ}, kpTraceTensorFactors D C.ε.val f F →
    hδ.Units C m p f F → ∀ (g : ∀ y : V, SchwartzBruhat ((E) y)),
    (∀ y : V, F ((i₀) y.val) = C.kpTraceSelectedFactor y.val (b y) (g y)) →
  ∀ {u : ℂ}, C.ArchBlockValue α hν X.property.2.1 F u →
  let U := kpTraceAdelicCoverTest D C.levels C.proj (Nat.succ_ne_zero r)
    (fun x => Subtype.ext x.property) m₀ t F
  ∀ (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν), kpTraceTensorOperator D σ hν Ω C.ε.val dg U
    (kpTraceCutoffAverage (Subgroup.center M).subtype ψ ρ z U) T →
  kpDiscreteTraceWeight A T X.val = s * (C.isotypicProduct μ hν X.val g * u)

set_option backward.isDefEq.respectTransparency false in
/-- A realized family of tensors admits a common nonzero scale on the corrected spectrum. -/
theorem exists_weightFormula [MeasurableSpace (Subgroup.center H)]
    {m₀ : Measure ℝ≥0ˣ} {ν₀ : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ i : Y, Measure (Subgroup.center ((L) i))} {p : ∀ i : Y, Measure (Subgroup.center ((B) i))}
    {a t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    {ξ : ∀ i : Y, Subgroup.center ((L) i) →* ℂˣ} {η : ∀ i : Y, Subgroup.center ((B) i) →* ℂˣ}
    (h : C.RealizesTensor m₀ ν₀ ρ m p a t χ Ω ψ ξ η) (ht : t ≠ 0) [m₀.IsHaarMeasure]
    [∀ i : Y, BorelSpace (Subgroup.center ((L) i))] [∀ i, (m i).IsHaarMeasure]
    {w : Subgroup.center H → ℂ} {z : Subgroup.center M → ℂ} (hw : C.Cutoffs w z)
    (dg : Measure M) (α : Measure (P)) (μ : ∀ y, Measure ((E) y)) [∀ y, (μ y).IsHaarMeasure]
    (b : V → ℝ≥0) (hb : ∀ y, 0 < b y) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    ∀ [∀ i : Y, BorelSpace (Subgroup.center ((B) i))] [∀ i, (p i).IsHaarMeasure]
      [BorelSpace (P)] [α.IsHaarMeasure] [BorelSpace M] [dg.IsHaarMeasure] [ρ.IsHaarMeasure],
    (∀ y : V, IsHomeomorph (C.traceLocalEquiv y.val).symm) →
    ∃ s : ℂ, s ≠ 0 ∧ hδ.WeightFormula C m₀ t dg ρ ψ z α m p μ b s := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro _ _ _ _ _ _ _ he
  obtain ⟨T,hT,hn⟩ := (h.averages C).exists_normalizedBlock C T₀
  obtain ⟨l,v,hv',hsub,d,k,hk,hblock⟩ := hδ.exists_distributionBlock C hT μ p b hb he
  have ho (i : Y) (hi : i ∉ Set.range v ∪ S) : IsCompact ((D).liftedLevel i : Set ((B) i)) ∧
      IsOpen ((D).liftedLevel i : Set ((B) i)) := by
    cases i with
    | inr y => exact (hi (Or.inr (inr_mem_kpArchimedeanPlaces y))).elim
    | inl y =>
      have hy : y ∉ V := fun hy => hi (Or.inl (hsub y (hT (hδ.1 hy))))
      exact C.tameLevel_compact_open y (hv ⟨y,hy⟩)
  have hω (x : Z) (y : Subgroup.center M) (hy : q x.val = y.val) : ψ y = Ω x := by
    have hx : kpTraceCentreSnd d₀ x = y := by
      apply Subtype.ext
      change (d₀ x.val).2 = y.val
      rw [kpTraceCoverSplit_apply]
      exact hy
    rw [← hx]
    exact h.2.2.1 x
  obtain ⟨s,hs,hformula⟩ := C.exists_blockScale v hv' d α dg ρ m₀ t ht ho Ω ψ (h.rational C).2 hω z hw.2
  refine ⟨s * k,mul_ne_zero hs hk,?_⟩
  intro ν hν _ A X hX f F hF hU g hg u hu U R hR
  obtain ⟨h₁,h₂⟩ := hU.outside C hδ hT v hsub hn
  have h₃ := hblock hν X g F hg (fun y => (hU y).2)
  exact (hformula hν X.property.1 X.property.2.1 hX (hδ.outsideLine C hT v hsub hν X)
    hF h₁ h₂ h₃ hu R hR).trans (by rw [mul_assoc s, mul_assoc k])

end CorrectedPlaces
end Langlands.KazhdanPatterson.KPTraceCoverData
