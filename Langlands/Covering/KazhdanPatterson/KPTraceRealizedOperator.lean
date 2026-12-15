import Langlands.Covering.KazhdanPatterson.KPTraceTensorOperator
import Langlands.Covering.KazhdanPatterson.KPTraceTensorComparison

/-! # The covering operator for a realized adelic tensor -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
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
open QuotientIntegration Analysis Analysis.OperatorIdeals
local notation "d" => kpTraceCoverSplit D C.levels C.proj (Nat.succ_ne_zero r)
  (fun a => Subtype.ext a.property)
local notation "τ" => fun v => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs

/-- The local regularity and vanishing assumptions needed to construct the
covering operator, expressed in the coordinates of the local comparison. -/
def CoverRegularity [∀ i, MeasurableSpace (B i)]
    (μᵥ : ∀ i : V, Measure (B i)) (u : ∀ i : V, B i → ℂ) : Prop :=
  letI := C.topology
  (∀ v : Global.FinitePlace K, IsLocallyConstant (u (.inl v))) ∧
  kpTraceArchConvolution D μᵥ C.ε.val u ∧
  ∃ (v : Global.FinitePlace K) (S : LocalSplitData (projection ((τ) v))),
    letI := S.topology
    letI : MeasurableSpace ((τ) v).Extension := borel _
    ∃ a, u (.inl v) = a ∘ (j v) ∧ IsCoverSupercuspForm ((τ) v) a

/-- Realize the cover side of the operator comparison with the prescribed
central cutoff, retaining the integral formula and the spectral range. -/
theorem RealizesTensor.exists_coverOperator [MeasurableSpace H] [MeasurableSpace M]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    (h : C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η)
    [α.IsHaarMeasure] [α.IsMulRightInvariant]
    [∀ i, MeasurableSpace (B i)] (μᵥ : ∀ i : V, Measure (B i))
    {f : ∀ i : V, (L) i → ℂ} {u : ∀ i : V, B i → ℂ}
    (hfac : letI := C.topology; kpTraceTensorFactors D C.ε.val f u)
    (hu : C.CoverRegularity μᵥ u)
    {w : Subgroup.center H → ℂ} {z : Subgroup.center M → ℂ} (hw : C.Cutoffs w z) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    letI := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj (Nat.succ_ne_zero r)
    ∀ [∀ i, BorelSpace (B i)] [∀ i, (μᵥ i).IsHaarMeasure]
      [BorelSpace M] [ρ.IsHaarMeasure]
      {δ : Measure (KPAutomorphicQuotient D σ)} (hδ : IsKPQuotientRightInvariant D σ δ),
      δ ≠ 0 → ∀ [IsFiniteMeasure δ] (μ : Measure M) [μ.IsHaarMeasure] [μ.IsMulRightInvariant],
    let U := kpTraceAdelicCoverTest D C.levels C.proj (Nat.succ_ne_zero r)
      (fun a => Subtype.ext a.property) α t u
    let F := kpTraceCutoffAverage (Subgroup.center M).subtype ψ ρ z U
    ∃ T, kpTraceTensorOperator D σ hδ Ω C.ε.val μ U F T ∧
      kpTraceOperatorTrace Γ μ F (operatorTrace T) := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  let := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj (Nat.succ_ne_zero r)
  intro _ _ _ _ δ hδ hn _ μ _ _ U F
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hm,hm',hm''⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  obtain ⟨_,_,hc,hk,_⟩ := h.2.2.2.2.2 f u hfac
  let s := (h.rational C).2.test ρ hw.2 hc hk
  have hz (x : Z) (y : Subgroup.center M) (hy : q x.val = y.val) : s.ω y = Ω x := by
    have he : kpTraceCentreSnd d x = y := by
      apply Subtype.ext
      change (d x.val).2 = y.val
      rw [kpTraceCoverSplit_apply]
      exact hy
    rw [← he]
    exact h.2.2.1 x
  obtain ⟨hl,ha,v,S,hv⟩ := hu
  let := S.topology
  let := S.isTopologicalGroup
  let : MeasurableSpace ((τ) v).Extension := borel _
  let : BorelSpace ((τ) v).Extension := ⟨rfl⟩
  obtain ⟨a,he,hs⟩ := hv
  exact hfac.exists_operator D C.levels C.proj σ hσ hδ (j v) μᵥ hl ha he hs
    (C.isHomeomorph_twisted v S) (WeilHilbertSymbol.kpTraceTwistedEquiv_right hζ c C.hc C.ρ C.hJ C.s C.hs v)
    (Nat.succ_ne_zero r) (fun a => Subtype.ext a.property) hn Ω h.1.2.2.2.1 α t μ s hz rfl

end KPTraceCoverData
end Langlands.KazhdanPatterson
