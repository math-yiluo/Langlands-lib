import Langlands.Covering.KazhdanPatterson.KPFixedCentreComponents
import Langlands.Covering.KazhdanPatterson.KPFixedCentreOrdinary
import Langlands.Covering.KazhdanPatterson.KPGoodRegularSupportProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoLiftFromTraces
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTargets
import Langlands.Covering.KazhdanPatterson.KPIsotypicComponentUniqueness

/-! # Detecting the prescribed global lift condition from one local model -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open MeasureTheory Langlands.Global NumberField IsDedekindDomain
open Langlands.GeneralLinear Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

open scoped Classical

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r' : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r' + 1) c) (v : HeightOneSpectrum (𝓞 K))

local notation "σᵥ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "jᵥ" => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
local notation "εᵥ" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "Ωᵥ" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "κᵥ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
local notation "Hᵥ" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
set_option quotPrecheck false in
local notation "Gᵥ" => GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion

set_option quotPrecheck false in
local notation "Fᵥ" => (HeightOneSpectrum.adicAbv K v).Completion

set_option maxHeartbeats 1100000

variable [CompactSpace (AdeleQuotient K)]
  (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
  (S : CuspidalOperatorRealization K r')
  {V₀ W₀ : Type} [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀]

/-- A fixed model of a local lift to the prescribed cuspidal component,
with the specified full central character. -/
def IsFixedCentreTarget (D : LocalSplitData (projection σᵥ))
    (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
    (ρ₀ : Representation ℂ (σᵥ).Extension V₀) (π₀ : Representation ℂ Gᵥ W₀) : Prop :=
  IsCuspidalRealizationLocalComponent S v
    (MonoidHom.comp π₀ (Matrix.GeneralLinearGroup.map (e v).toRingHom)) ∧
  IsKPCharacterLiftWithCentre (kpFinitePlace_natCast_ne_zero v)
    κᵥ Hᵥ c D εᵥ (Ωᵥ Ω) ρ₀ π₀

set_option hygiene false in
local notation "L" => IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property e

/-- Inside the fixed central character the existential lift condition is
exactly isotypy for the chosen covered target. No ellipticity is needed. -/
theorem globalLift_iff_target_isotypic
    (D : LocalSplitData (projection σᵥ)) (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
    (ρ₀ : Representation ℂ (σᵥ).Extension V₀) (π₀ : Representation ℂ Gᵥ W₀)
    (ht : C.IsFixedCentreTarget v e S D Ω ρ₀ π₀) :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      {hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν}
      {X : Submodule ℂ (Lp ℂ 2 ν)}, HasKPCentralAction ν hν Ω X →
      (L ν hν S X ↔ IsKPL2RightTranslationIsotypic ν hν ρ₀ jᵥ X) := by
  let := C.topology
  let := D.topology
  intro ν hν X hz
  have hD := C.isHomeomorph_twisted v D
  constructor
  · rintro ⟨U, W, g, m, g', m', ρ, π, his, hπ, D', hd, h⟩
    have hl := h.change_split (D' := D) (kpLocalTopology_eq hd hD)
    have hz' := hz.finite_scalar hζ c C.hc C.ρ C.hJ C.s C.hs v his hl.1
    obtain ⟨j⟩ := hπ.nonempty_equiv (e v) ht.1 hl.2.2.1 ht.2.2.2.2.1
    let R : KPGenuineSmoothRep.{0, 0} σᵥ D.topology εᵥ :=
      ⟨SmoothRep.of ρ hl.2.2.2.choose.1, hl.2.1⟩
    let R₀ : KPGenuineSmoothRep.{0, 0} σᵥ D.topology εᵥ :=
      ⟨SmoothRep.of ρ₀ ht.2.2.2.2.2.choose.1, ht.2.2.2.1⟩
    have : CharZero Fᵥ := charZero_of_injective_algebraMap (algebraMap K _).injective
    have huniq := kpCoverLiftUniqueness_of_starCharacterDetermination
      (kpStarCharacterDeterminationReduction kpGoodRegularSupport kpCharacterLocalIntegrability)
    obtain ⟨u⟩ := huniq Fᵥ n (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
      (kpFinitePlace_natCast_ne_zero v) (kpFinitePlace_rootsOfUnity_pow v) Hᵥ (Or.inr rfl)
      (r' + 1) (Nat.succ_pos _) c (C.hc (.inl v)) (kpFinitePlaceKernelCharacter hζ v C.ρ)
      (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff)
      D εᵥ (Ωᵥ Ω) R R₀ W₀ π₀ hz' ht.2.1 (hl.of_equiv_right j) ht.2.2
    exact his.of_equiv (SmoothRep.equivOfIso ((_root_.CategoryTheory.ObjectProperty.ι _).mapIso u))
  · exact fun his => ⟨V₀, W₀, _, _, _, _, ρ₀, π₀, his, ht.1, D, hD, ht.2.2⟩

/-- On an admissible irreducible model for the given subspace, a lift is
therefore equivalent to agreement with the covered target. -/
theorem globalLift_iff_target_equiv
    (D : LocalSplitData (projection σᵥ)) (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
    (ρ₀ : Representation ℂ (σᵥ).Extension V₀) (π₀ : Representation ℂ Gᵥ W₀)
    (ht : C.IsFixedCentreTarget v e S D Ω ρ₀ π₀)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (σᵥ).Extension V) :
    letI := C.topology
    letI := D.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      {hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν}
      {X : Submodule ℂ (Lp ℂ 2 ν)}, HasKPCentralAction ν hν Ω X →
      IsAdmissible ρ → ρ.IsIrreducible → IsKPL2RightTranslationIsotypic ν hν ρ jᵥ X →
      (L ν hν S X ↔ Nonempty (ρ.Equiv ρ₀)) := by
  let := C.topology
  let := D.topology
  let := D.isTopologicalGroup
  let := D.t2Space
  let := D.locallyCompactSpace
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fᵥ (r' + 1)
  have := D.totallyDisconnectedSpace
  intro ν hν X hz ha hi his
  rw [C.globalLift_iff_target_isotypic v e S D Ω ρ₀ π₀ ht hz]
  exact ⟨fun h => his.nonempty_equiv h ha ht.2.2.2.2.2.choose.1 hi ht.2.2.1,
    fun j => his.of_equiv j.some⟩

end Langlands.KazhdanPatterson.KPTraceCoverData
