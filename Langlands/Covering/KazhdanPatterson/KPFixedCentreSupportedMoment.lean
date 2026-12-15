import Langlands.Covering.KazhdanPatterson.KPFixedCentreTameWord

/-! # Spherical moments determined on lifted support -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Filter NumberField IsDedekindDomain Langlands.Global Langlands.Analysis Langlands.Analysis.OperatorIdeals
open NormalizedTwoCocycle.Extension (inl projection)
attribute [local instance] trivialCoefficientAction

section General
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  [∀ i, TopologicalSpace (D.localCocycle i).Extension]
  {σ : RationalGL K r →* D.cocycle.Extension}
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology
open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.Hecke.HeckeAlgebra
open Langlands.TraceFormula.RestrictedTensor
open scoped Classical
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun i => NormalizedTwoCocycle.Extension (D.localCocycle i)
variable [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]

/-- A spherical replacement whose requested multiplier is imposed only on
lifted support. The initial factor is left invariant at this tame level. -/
def IsKPSupportedReplacement (hν : IsKPQuotientRightInvariant D σ ν) (X : Submodule ℂ (Lp ℂ 2 ν))
    (i : V) (b b' : L i → ℂ) (c : ℂ) : Prop :=
  HasKPTameModel hν X i ∧ (∀ k ∈ D.liftedLevel i, ∀ x, b (k * x) = b x) ∧
  ∃ z, IsKPSphericalReplacement hν X i b b' z ∧ (HasKPLiftedSupport hν X i → z = c)

variable {C : Set (Submodule ℂ (Lp ℂ 2 ν))}
  [Finite A]
  (hr : r ≠ 0) (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) (hA : ∀ a : A, a ^ n = 1)
variable [IsTopologicalGroup (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [T2Space (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [LocallyCompactSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [SecondCountableTopology (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [MeasurableSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [BorelSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  {Γ : Subgroup (D.cocycle.Extension ⧸ kpSplitCentreLift D)}
  {t : KPTraceCentralTest Γ} {dg : Measure (D.cocycle.Extension ⧸ kpSplitCentreLift D)}
  {F : ∀ i, (D.localCocycle i).Extension → ℂ}
variable [IsFiniteMeasure ν] [t.μ.IsHaarMeasure] [DiscreteTopology (Γ.subgroupOf
    (Subgroup.center (D.cocycle.Extension ⧸ kpSplitCentreLift D)))]
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  {w : C → ℂ}
  {F' : ∀ i, (D.localCocycle i).Extension → ℂ}

include hr hOpen hπ hA hσ

/-- It suffices to prescribe the multiplier on lifted support because the
original weight is zero elsewhere. -/
theorem HasKPSectorWeights.supported (hw : HasKPSectorWeights hν C t dg F w)
    (S : Finset V) (c : C → V → ℂ) (hoff : ∀ i ∉ S, F' i = F i)
    (hon : ∀ j : C, ∀ i ∈ S, IsKPSupportedReplacement hν j.val i (F i) (F' i) (c j i)) :
    HasKPSectorWeights hν C t dg F' (fun j => (∏ i ∈ S, c j i) * w j) := by
  have hex (j : C) (i : V) : ∃ z, i ∈ S →
      IsKPSphericalReplacement hν j.val i (F i) (F' i) z ∧ (w j ≠ 0 → z = c j i) := by
    by_cases h : i ∈ S
    · obtain ⟨hm,hb,z,hz,he⟩ := hon j i h
      refine ⟨z,fun _ => ⟨hz,fun hn => he ?_⟩⟩
      obtain ⟨_,_,_,_,_,_,μ,_,_⟩ := hz
      exact hw.liftedSupport hr hOpen hπ hA hσ j hn i hm μ hb
    exact ⟨0,fun hi => (h hi).elim⟩
  choose z hz using hex
  have he : (fun j => (∏ i ∈ S, c j i) * w j) = fun j => (∏ i ∈ S, z j i) * w j := by
    funext j
    by_cases hn : w j = 0
    · simp [hn]
    exact congrArg (· * w j) (Finset.prod_congr rfl (fun i hi => ((hz j i hi).2 hn).symm))
  rw [he]
  exact hw.finite hr hOpen hπ hA hσ S z hoff (fun j i hi => (hz j i hi).1)

/-- The trace sum after substitution is the moment with the prescribed multipliers. -/
theorem HasKPSectorWeights.supportedMoment (hw : HasKPSectorWeights hν C t dg F w)
    (S : Finset V) (c : C → V → ℂ) (hoff : ∀ i ∉ S, F' i = F i)
    (hon : ∀ j : C, ∀ i ∈ S, IsKPSupportedReplacement hν j.val i (F i) (F' i) (c j i))
    {w' : C → ℂ} (hw' : HasKPSectorWeights hν C t dg F' w') {a : ℂ} (ha : HasSum w' a) :
    HasSum (fun j => (∏ i ∈ S, c j i) * w j) a := by
  rw [hw'.unique hr hOpen hπ hA hσ (hw.supported hr hOpen hπ hA hσ S c hoff hon)] at ha
  exact ha

end General
namespace KPTraceCoverData
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)

section Local

variable (v : HeightOneSpectrum (𝓞 K))
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)

local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "D" => C.tameSplit v hv
local notation "G" => (σ).Extension
local notation "L" => (C.datum.localCocycle (.inl v)).Extension
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "E" => CompletionPadic.padicField v

/-- A standard word, with the scalar computed from the tame parameter,
gives a supported replacement on every genuine discrete summand. -/
theorem tameWord_supported :
    letI := C.topology
    letI := C.group
    letI := (D).topology
    letI : MeasurableSpace G := borel _
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (μ : Measure G) [μ.IsHaarMeasure] (ϖ : Fvˣ) (b : L → ℂ),
      (∀ k ∈ C.datum.liftedLevel (.inl v), ∀ x, b (k * x) = b x) →
    ∀ {X : Submodule ℂ (Lp ℂ 2 ν)}, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
    ∀ l : List (Fin (r+2) × Bool), IsKPSupportedReplacement hν X (.inl v) b
      (C.tameWordFactor v hv μ ϖ l b) (kpCornerWord (standardHeckeScalar E
        (C.tameParameter v hv hν μ ϖ X)) l) := by
  let := C.topology
  have := C.group
  let := (D).topology
  let : MeasurableSpace G := borel _
  intro ν hν hfin μ hμ ϖ b hb X hx l
  obtain ⟨z,hz,he⟩ := C.tameWord_replacement v hv hν μ ϖ b hb hx
  exact ⟨C.tameModel v hv hν hx,hb,z l,hz l,fun hs => he hs l⟩

end Local
end KPTraceCoverData
end Langlands.KazhdanPatterson
