import Langlands.Covering.KazhdanPatterson.KPFixedCentreSupportedMoment

/-! # Bounded local word systems for central traces -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Correspondence
open Langlands.Unramified Langlands.Hecke.HeckeAlgebra

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

section General
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  [∀ i, TopologicalSpace (D.localCocycle i).Extension]
  {σ : RationalGL K r →* D.cocycle.Extension}
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}
variable [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]

/-- A family of local tests realizing all words on the discrete spectrum,
with each letter bounded uniformly over the summands with lifted support. -/
def IsKPTameWordSystem (hν : IsKPQuotientRightInvariant D σ ν) (ε : A →* ℂˣ)
    (i : KTheory.NumberFieldPlace K) {I : Type} (b : (D.localCocycle i).Extension → ℂ)
    (f : List (I × Bool) → (D.localCocycle i).Extension → ℂ)
    (s : Submodule ℂ (Lp ℂ 2 ν) → I → ℂ) : Prop :=
  (∀ X, IsKPDiscreteAutomorphicRepresentation ν hν ε X → ∀ l,
    IsKPSupportedReplacement hν X i b (f l) (kpCornerWord (s X) l)) ∧
  ∀ k, ∃ M : ℝ, ∀ X, IsKPDiscreteAutomorphicRepresentation ν hν ε X →
    HasKPLiftedSupport hν X i → ‖s X k‖ ≤ M

end General

namespace KPTraceCoverData

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)

section Local

variable (v : HeightOneSpectrum (𝓞 K))
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)

local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "j" => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
local notation "D" => C.tameSplit v hv
local notation "G" => (σ).Extension
local notation "L" => (C.datum.localCocycle (.inl v)).Extension
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "U" => kpLiftOpenSubgroup σ D
local notation "hU" => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized v hv)
local notation "E" => CompletionPadic.padicField v

/-- The normalized power tests and their adjoints form a bounded local
word system with the scalars of the tame parameter. -/
theorem tameWordSystem :
    letI := C.topology
    letI := C.group
    letI := (D).topology
    letI : MeasurableSpace G := borel _
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (μ : Measure G) [μ.IsHaarMeasure] (ϖ : Fvˣ) (b : L → ℂ),
      (∀ k ∈ C.datum.liftedLevel (.inl v), ∀ x, b (k * x) = b x) →
      IsKPTameWordSystem hν C.ε.val (.inl v) b (fun l => C.tameWordFactor v hv μ ϖ l b)
        (fun X => standardHeckeScalar E (C.tameParameter v hv hν μ ϖ X)) := by
  let := C.topology
  have := C.group
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
  have := (D).t2Space
  have := (D).locallyCompactSpace
  have := (D).totallyDisconnectedSpace
  have := localSplit_secondCountableTopology σ D
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  intro ν hν hfin μ hμ ϖ b hb
  have : μ.IsMulRightInvariant := ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
    (kpCover_modularCharacter σ D (kpFinitePlace_natCast_ne_zero v)) μ
  have := HarishChandraSchwartz.isInvInvariant_of_isMulLeftInvariant_of_isMulRightInvariant μ
  let f := kpCoverStandardTest σ μ U hU ϖ
  refine ⟨fun _ hx => C.tameWord_supported v hv hν μ ϖ b hb hx, ?_⟩
  intro k
  refine ⟨∫ g, ‖f k g‖ ∂μ, ?_⟩
  intro X hx hs
  obtain ⟨V,_,_,τ,ha,hi,his,hd⟩ := C.hasTameLine_of_liftedSupport v hv hν hx hs
  exact (kpIsotypicCharacter_word hν μ j (C.continuous_twisted_orbit v D ν hν hfin)
    U hU E f X hx.1 τ ha hi his hd (kpCoverStandardTest_zero σ μ U hU ϖ)
    (kpCoverStandardTest_last_isUnit σ μ U hU ϖ)).1 k

end Local
end KPTraceCoverData
end Langlands.KazhdanPatterson
