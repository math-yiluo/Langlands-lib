import Langlands.Covering.KazhdanPatterson.KPFixedCentreTameOutside
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSectorSelect

/-! # Outside Hecke words detecting the prescribed lift -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open Langlands.BaseChange Langlands.TraceFormula GeneralLinear.Iwasawa

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : HeightOneSpectrum (𝓞 K))

local notation "G" => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension
local notation "L" => (C.datum.localCocycle (.inl v)).Extension
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "J" => List (Fin (r+2) × Bool)

/-- The operators are the actual twisted convolutions for one choice of
uniformizer with standard generators and one Haar measure. -/
def IsTameWordOperator (T : J → (L → ℂ) → L → ℂ) : Prop :=
  ∃ hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n,
  ∃ ϖ : Fvˣ, IsUniformizingElement (ValuativeRel.valuation Fv) ϖ ∧ HasKPStandardGenerators Fv r ϖ ∧
    letI := C.topology
    letI := (C.tameSplit v hv).topology
    letI : MeasurableSpace G := borel _
    ∃ (μ : Measure G) (_ : μ.IsHaarMeasure), T = C.tameWordFactor v hv μ ϖ

variable [CompactSpace (AdeleQuotient K)]
  (e : ∀ v : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
  (S : CuspidalOperatorRealization K r) (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)

/-- One operator serves every left invariant base factor and every finite
invariant quotient measure. The lift condition is tested in the given sector. -/
def SelectsLift (T : J → (L → ℂ) → L → ℂ) (p : Eigenvalues (r+1)) : Prop :=
  letI := C.topology
  letI := C.group
  ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
    (b : L → ℂ), (∀ k ∈ C.datum.liftedLevel (.inl v), ∀ x, b (k * x) = b x) →
    IsKPSectorSelector hν C.ε.val Ω v b (fun l => T l b) p
      (IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property e ν hν S)

private theorem operator_of_target (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n) (ϖ : Fvˣ)
    (hϖ : IsUniformizingElement (ValuativeRel.valuation Fv) ϖ) (hg : HasKPStandardGenerators Fv r ϖ)
    (p : Eigenvalues (r+1))
    (ht : letI := (C.tameSplit v hv).topology
          letI : MeasurableSpace G := borel _
          ∀ (μ : Measure G) [μ.IsHaarMeasure], C.HasTameTarget v hv e S Ω μ ϖ p) :
    ∃ T, C.IsTameWordOperator v T ∧ C.SelectsLift v e S Ω T p := by
  let D := C.tameSplit v hv
  let := C.topology
  have := C.group
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
  have := D.locallyCompactSpace
  have := D.t2Space
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  refine ⟨C.tameWordFactor v hv μ ϖ, ⟨hv, ϖ, hϖ, hg, μ, inferInstance, rfl⟩, ?_⟩
  intro ν hν hfin b hb
  exact C.tameSelector v hv e S Ω hν μ ϖ hϖ hg p (ht μ) b hb

variable {V : Finset (Global.FinitePlace K)}

/-- Choose the Hecke operators simultaneously at all outside places. -/
theorem HasTameTargetsOutside.selectors (h : C.HasTameTargetsOutside e S Ω V) :
    ∃ T : ∀ w : {v // v ∉ V}, J → ((C.datum.localCocycle (.inl w.val)).Extension → ℂ) →
        (C.datum.localCocycle (.inl w.val)).Extension → ℂ,
      ∀ w : {v // v ∉ V}, C.IsTameWordOperator w.val (T w) ∧ C.SelectsLift w.val e S Ω (T w)
        (kpLinearParameters r V (PositiveRankCuspidalClass.ofFixedRank S.isoClass) w) := by
  have op : ∀ w : {v // v ∉ V}, ∃ T, C.IsTameWordOperator w.val T ∧ C.SelectsLift w.val e S Ω T
      (kpLinearParameters r V (PositiveRankCuspidalClass.ofFixedRank S.isoClass) w) := by
    intro w
    obtain ⟨hv, ϖ, hϖ, hg, ht⟩ := h.2 w
    exact C.operator_of_target w.val e S Ω hv ϖ hϖ hg
      (kpLinearParameters r V (PositiveRankCuspidalClass.ofFixedRank S.isoClass) w) ht
  exact Classical.axiomOfChoice op

end Langlands.KazhdanPatterson.KPTraceCoverData
