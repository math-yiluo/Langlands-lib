import Langlands.Covering.KazhdanPatterson.KPTraceRealizedCoverBlock
import Langlands.Covering.KazhdanPatterson.KPTraceBlockScale
import Langlands.Covering.KazhdanPatterson.KPTraceTameIsolation

/-! # Discrete trace weights on the tame covering index -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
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
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
private local instance splitBorel : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "S" => kpArchimedeanPlaces K
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "d₀" => kpTraceCoverSplit D C.levels C.proj (Nat.succ_ne_zero r)
  (fun a => Subtype.ext a.property)

open Langlands.Covering.GenuineAutomorphic
open scoped KPTracePlace
open NormalizedTwoCocycle.Extension (inl)
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable (V : Finset (Global.FinitePlace K))
local notation "W" => {w // w ∉ V}
local notation "i₀" => fun w : Global.FinitePlace K => (Sum.inl w : Y)
local notation "tame" => kpNumberFieldTamePlaces (K := K) n
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
local notation "j" => fun v => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
local notation "Ωᵥ" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs

theorem trivialCorrections {Ω : Z →* ℂˣ} (hΩ : C.OutsideCentre Ω V)
    (hv : ∀ w : W, i₀ w.val ∈ tame) : C.CorrectedPlaces Ω V V hv (fun _ => 1) := by
  refine ⟨Finset.Subset.refl V,hΩ,?_⟩
  intro w
  let := (C.tameSplit w.val (hv w)).topology
  refine ⟨⟨IsLocallyConstant.one,fun _ _ => rfl,?_⟩,fun _ => rfl⟩
  intro z hz
  rw [MonoidHom.one_apply, map_one, one_mul, ← C.kpTrace_twisted_restriction w.val Ω]
  exact hΩ w.val w.property (Subgroup.centerCongr (C.traceLocalEquiv w.val) z)
    ((C.traceLocalEquiv_level w.val (hv w) z.val).mpr hz)

theorem tameIndex_trivialCorrections {Ω : Z →* ℂˣ} {hv : ∀ w : W, i₀ w.val ∈ tame}
    (hδ : C.CorrectedPlaces Ω V V hv (fun _ => 1)) :
    letI := C.topology
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant D σ ν)
      {A : Set (Submodule ℂ (Lp ℂ 2 ν))} (X : C.tameTraceIndex V hv hν A),
    ∃ X' : hδ.traceIndex C hν A, X'.val = X.val := by
  let := C.topology
  intro ν hν A X
  obtain ⟨hX,hdis,x,hx,hne,hfix⟩ := X.property
  refine ⟨⟨X.val,hX,hdis,x,hx,hne,?_⟩,rfl⟩
  intro w g hg
  have he : hδ.embedding C w = j w.val := by
    ext1 y
    change j w.val (inl (σ₀ w) 1 * y) = _
    rw [map_one, one_mul]
  rw [he]
  exact hfix w g hg

variable (d : ∀ z : V, C.Component z.val)

/-- The scale is common to the tame index and the genuine local models
of each summand are independent of the selected test pairs. -/
def RealizedCoverWeightStatement : Prop :=
  ∀ [∀ i : Y, MeasurableSpace (Subgroup.center (L i))]
    [∀ i : Y, MeasurableSpace (Subgroup.center (B i))]
    [MeasurableSpace M] [MeasurableSpace (Subgroup.center H)]
    [Fintype ↥(kpArchimedeanPlaces K)] [MeasurableSpace (P)]
    {m₀ : Measure ℝ≥0ˣ} {ν₀ : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ i : Y, Measure (Subgroup.center (L i))} {p : ∀ i : Y, Measure (Subgroup.center (B i))}
    {a t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    {ξ : ∀ i : Y, Subgroup.center (L i) →* ℂˣ} {η : ∀ i : Y, Subgroup.center (B i) →* ℂˣ}
    (_h : C.RealizesTensor m₀ ν₀ ρ m p a t χ Ω ψ ξ η) (_ht : t ≠ 0) [m₀.IsHaarMeasure]
    [∀ i : Y, BorelSpace (Subgroup.center (L i))] [∀ i, (m i).IsHaarMeasure]
    {w : Subgroup.center H → ℂ} {z : Subgroup.center M → ℂ} (_hw : C.Cutoffs w z)
    (dg : Measure M) (α : Measure (P)) (b : V → ℝ≥0) (_hb : ∀ y, 0 < b y)
    (hv : ∀ y : W, i₀ y.val ∈ tame) (_hΩ : C.OutsideCentre Ω V),
  letI := C.topology
  letI := C.group
  letI := (D).adelicTopology
  letI := (D).adelic_isTopologicalGroup C.levels
  ∀ [∀ i : Y, BorelSpace (Subgroup.center (B i))] [∀ i, (p i).IsHaarMeasure]
    [BorelSpace (P)] [α.IsHaarMeasure] [BorelSpace M] [dg.IsHaarMeasure] [ρ.IsHaarMeasure],
  ∃ s : ℂ, s ≠ 0 ∧
  ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant D σ ν) [IsFiniteMeasure ν]
    {A : Set (Submodule ℂ (Lp ℂ 2 ν))} (X : C.tameTraceIndex V hv hν A), HasKPCentralAction ν hν Ω X.val →
  ∃ q₀ : ∀ y : V, (C.tracePlace (d y)).Term,
    (∀ y : V, IsKPL2RightTranslationIsotypic ν hν (q₀ y).L.obj.representation (j y.val) X.val ∧
      (q₀ y).χ.character = Ωᵥ y.val Ω) ∧
  ∀ {f : ∀ i : Y, L i → ℂ} {F : ∀ i : Y, B i → ℂ}, kpTraceTensorFactors D C.ε.val f F →
    C.TameOutside m p ξ η (V.disjSum Finset.univ) f F → ∀ x : ∀ y : V, (C.tracePlace (d y)).Test,
    (∀ y : V, F (i₀ y.val) = C.selectedCover (d y) (b y) (x y)) →
  ∀ {u : ℂ}, C.ArchBlockValue α hν X.property.2.1 F u →
  let U := kpTraceAdelicCoverTest D C.levels C.proj (Nat.succ_ne_zero r)
    (fun y => Subtype.ext y.property) m₀ t F
  ∀ (R : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν), kpTraceTensorOperator D σ hν Ω C.ε.val dg U
    (kpTraceCutoffAverage (Subgroup.center M).subtype ψ ρ z U) R →
  kpDiscreteTraceWeight A R X.val = s * ((∏ y : V, (C.tracePlace (d y)).cover (q₀ y) (x y)) * u)

set_option backward.isDefEq.respectTransparency false in
theorem realizedCoverWeight : C.RealizedCoverWeightStatement V d := by
  intro _ _ _ _ _ _ m₀ ν₀ ρ m p a t χ Ω ψ ξ η h ht _ _ _ w z hw dg α b hb hv hΩ
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro _ _ _ _ _ _ _
  have hδ := C.trivialCorrections V hΩ hv
  obtain ⟨T,hT,hn⟩ := (h.averages C).exists_normalizedBlock C V
  obtain ⟨l,v,hv',hsub,e,k,hk,hblock⟩ := C.realizedCoverBlock V d Ω V T hv (fun _ => 1) hδ hT p b hb
  have ho (i : Y) (hi : i ∉ Set.range v ∪ S) : IsCompact ((D).liftedLevel i : Set (B i)) ∧
      IsOpen ((D).liftedLevel i : Set (B i)) := by
    cases i with
    | inr y => exact (hi (Or.inr (inr_mem_kpArchimedeanPlaces y))).elim
    | inl y =>
      have hy : y ∉ V := fun hy => hi (Or.inl (hsub y (hT hy)))
      exact C.tameLevel_compact_open y (hv ⟨y,hy⟩)
  have hω (x : Z) (y : Subgroup.center M) (hy : q x.val = y.val) : ψ y = Ω x := by
    have hx : kpTraceCentreSnd d₀ x = y := by
      apply Subtype.ext
      change (d₀ x.val).2 = y.val
      rw [kpTraceCoverSplit_apply]
      exact hy
    rw [← hx]
    exact h.2.2.1 x
  obtain ⟨s,hs,hformula⟩ := C.exists_blockScale v hv' e α dg ρ m₀ t ht ho Ω ψ (h.rational C).2 hω z hw.2
  refine ⟨s * k,mul_ne_zero hs hk,?_⟩
  intro ν hν _ A X hX
  obtain ⟨⟨X',hX'⟩,he⟩ := C.tameIndex_trivialCorrections V hδ hν X
  change X' = X.val at he
  subst X'
  let X₀ : hδ.traceIndex C hν A := ⟨X.val,hX'⟩
  obtain ⟨q₀,hq,hprod⟩ := hblock hν X₀ hX
  refine ⟨q₀,hq,?_⟩
  intro f F hF hout x hx u hu U R hR
  have hU : hδ.Units C m p f F := by
    intro y
    obtain ⟨_,_,_,hl,hc⟩ := hout (i₀ y.val) (fun h => y.property (Finset.inl_mem_disjSum.mp h))
    refine ⟨hl,?_⟩
    rw [C.correctedCoverUnit_trivial y.val (hv y) _ (hδ.2.2 y).1 rfl]
    exact hc
  obtain ⟨h₁,h₂⟩ := hU.outside C hδ hT v hsub hn
  have h₃ := hprod x F hx (fun y => (hU y).2)
  exact (hformula hν X.property.1 X.property.2.1 hX (hδ.outsideLine C hT v hsub hν X₀)
    hF h₁ h₂ h₃ hu R hR).trans (by rw [mul_assoc s, mul_assoc k])

end Langlands.KazhdanPatterson.KPTraceCoverData
