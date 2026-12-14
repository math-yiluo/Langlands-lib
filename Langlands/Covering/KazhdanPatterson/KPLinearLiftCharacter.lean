import Langlands.Covering.KazhdanPatterson.KPGlobalLiftFibre
import Langlands.Covering.KazhdanPatterson.KPLiftPowerTest

/-! # Local lift characters indexed by cuspidal class -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Global GeneralLinear Automorphic NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity CompletionPadic
open Langlands.Unramified

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  {hc : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K w)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K w))}
  {ρ : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K w)).ker →* rootsOfUnity n K}
  {ε : rootsOfUnity n K →* ℂˣ} {hε : Function.Injective ε}
  {v : HeightOneSpectrum (𝓞 K)}

open HarmonicAnalysis Classical
open NormalizedTwoCocycle.Extension (projection)

set_option hygiene false in
local notation "L" => (HeightOneSpectrum.adicAbv K v).Completion
set_option hygiene false in
local notation "T" => kpFinitePlaceTwistedCocycle hζ v c hc ρ
set_option hygiene false in
local notation "G" => (T).Extension

variable {e : FiniteCompletion K v ≃+* L}

/-- The irreducible local components of two representatives of the same class agree
up to equivalence, including after passage through the completion isomorphism. -/
theorem IsCuspidalRealizationLocalComponent.equiv_of_same_class
    {S S' : CuspidalOperatorRealization K r} (hS : S.isoClass = S'.isoClass)
    {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {π : Representation ℂ (GeneralLinear (r + 1) L) W}
    {π' : Representation ℂ (GeneralLinear (r + 1) L) W'}
    (h : IsCuspidalRealizationLocalComponent S v (π.comp (Matrix.GeneralLinearGroup.map e.toRingHom)))
    (h' : IsCuspidalRealizationLocalComponent S' v (π'.comp (Matrix.GeneralLinearGroup.map e.toRingHom)))
    (hi : π.IsIrreducible) (hi' : π'.IsIrreducible) : Nonempty (π.Equiv π') := by
  have surj : Function.Surjective (Matrix.GeneralLinearGroup.map (n := Fin (r + 1))
      e.toRingHom) := (generalLinearRingEquiv (r := r+1) e).surjective
  have := (Clifford.isIrreducible_comp_iff_of_surjective _ surj π).mpr hi
  have := (Clifford.isIrreducible_comp_iff_of_surjective _ surj π').mpr hi'
  obtain ⟨f, hf⟩ := h.1
  have : Nontrivial S.realization.Space := not_subsingleton_iff_nontrivial.mp fun _ =>
    hf (Subsingleton.elim _ _)
  obtain ⟨E⟩ := CompactSplitting.nonempty_equiv_of_isotypicPart_eq_top_of_nontrivial
    _ _ _ h.2 (h'.of_isoClass_eq hS.symm).2
  refine ⟨Representation.Equiv.mk E.toLinearEquiv ?_⟩
  intro g
  obtain ⟨a, rfl⟩ := surj g
  exact E.toIntertwiningMap.isIntertwining' a

variable (hcoeff : ∀ w : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1 + 1))
    (a b : (placeCompletion K w)ˣ), ρ w (typeASteinbergDefect α a b) =
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)

set_option hygiene false in
local notation "Lift" => IsKPCharacterLift (kpFinitePlace_natCast_ne_zero v)
  (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 hc ρ)
  (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c

set_option maxHeartbeats 1500000 in
/-- Choose a distribution for each class admitting lift witnesses. Use zero elsewhere. -/
def kpLinearLiftCharacter (e : FiniteCompletion K v ≃+* L) (hε : Function.Injective ε)
    (D : LocalSplitData (projection T)) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace L (r + 1)
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace G := borel _
    haveI : BorelSpace G := ⟨rfl⟩
    ∀ (μ : Measure G) [μ.IsHaarMeasure], CuspidalOperatorRealization.IsoClass K r → Distribution G := by
  letI := D.topology
  haveI := D.isTopologicalGroup
  haveI := D.t2Space
  haveI := D.locallyCompactSpace
  haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace L (r + 1)
  haveI := D.totallyDisconnectedSpace
  letI : MeasurableSpace G := borel _
  haveI : BorelSpace G := ⟨rfl⟩
  intro μ _ C
  exact if h : ∃ χ : Distribution G, ∃ (S : CuspidalOperatorRealization K r)
      (W U : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : AddCommGroup U) (_ : Module ℂ U)
      (π : Representation ℂ (GeneralLinear (r + 1) L) W) (τ : Representation ℂ G U)
      (ht : IsAdmissible τ), S.isoClass = C ∧
      IsCuspidalRealizationLocalComponent S v (π.comp (Matrix.GeneralLinearGroup.map e.toRingHom)) ∧
      Lift D (kpFinitePlaceCoefficientCharacter hζ v ε hε) τ π ∧
      χ = Character.distribution μ τ ht then h.choose else 0

include hcoeff
set_option maxHeartbeats 2200000 in
/-- On tests vanishing over good regular nonpowers the chosen distribution agrees
with every presentation, unconditionally. -/
theorem kpLinearLiftCharacter_apply (D : LocalSplitData (projection T)) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace L (r + 1)
    letI := D.totallyDisconnectedSpace
    letI : MeasurableSpace G := borel _
    letI : BorelSpace G := ⟨rfl⟩
    ∀ (μ : Measure G) [μ.IsHaarMeasure] {S : CuspidalOperatorRealization K r}
      {W U : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
      {π : Representation ℂ (GeneralLinear (r + 1) L) W} {τ : Representation ℂ G U}
      (ht : IsAdmissible τ),
      IsCuspidalRealizationLocalComponent S v (π.comp (Matrix.GeneralLinearGroup.map e.toRingHom)) →
      Lift D (kpFinitePlaceCoefficientCharacter hζ v ε hε) τ π →
      ∀ (f : SchwartzBruhat G), (∀ g ∈ kpGoodRegularNonpowers T, f g = 0) →
        kpLinearLiftCharacter e hε D μ S.isoClass f = Character.distribution μ τ ht f := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace L (r + 1)
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  intro μ hμ S W U _ _ _ _ π τ ht h hl f hf
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K _).injective
  unfold kpLinearLiftCharacter
  split
  · rename_i hex
    obtain ⟨S', W', U', _, _, _, _, π', τ', ht', he, h', hl', eq⟩ := hex.choose_spec
    obtain ⟨E⟩ := h'.equiv_of_same_class he h hl'.2.2.1 hl.2.2.1
    rw [eq]
    have key := IsKPCharacterLift.distribution_eq_on_power_test
      (hn := kpFinitePlace_natCast_ne_zero v) (hA := kpFinitePlace_rootsOfUnity_pow v)
      (H := WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) (hc := hc (.inl v))
      (ψ := kpFinitePlaceKernelCharacter hζ v ρ) (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
      (.inr rfl) (Nat.succ_pos r) (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff)
      (c := c) D (kpFinitePlaceCoefficientCharacter hζ v ε hε) (hl'.of_equiv_right E) hl
    exact @key μ hμ ht' ht f hf
  · rename_i hn
    exact (hn ⟨_, S, W, U, _, _, _, _, π, τ, ht, rfl, h, hl, rfl⟩).elim

set_option maxHeartbeats 1700000 in
/-- Under good regular support and Mezo's first assumption the comparison holds
as an identity of distributions. -/
theorem kpLinearLiftCharacter_eq (support : KPGoodRegularSupportStatement)
    (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r + 1) c) (D : LocalSplitData (projection T)) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace L (r + 1)
    letI := D.totallyDisconnectedSpace
    letI : MeasurableSpace G := borel _
    letI : BorelSpace G := ⟨rfl⟩
    ∀ (μ : Measure G) [μ.IsHaarMeasure] {S : CuspidalOperatorRealization K r}
      {W U : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
      {π : Representation ℂ (GeneralLinear (r + 1) L) W} {τ : Representation ℂ G U}
      (ht : IsAdmissible τ),
      IsCuspidalRealizationLocalComponent S v (π.comp (Matrix.GeneralLinearGroup.map e.toRingHom)) →
      Lift D (kpFinitePlaceCoefficientCharacter hζ v ε hε) τ π →
      kpLinearLiftCharacter e hε D μ S.isoClass = Character.distribution μ τ ht := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace L (r + 1)
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  intro μ hμ S W U _ _ _ _ π τ ht h hl
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K _).injective
  have hempty : kpGoodRegularNonpowers T = ∅ :=
    kpGoodRegularNonpowers_eq_empty
      (hn := kpFinitePlace_natCast_ne_zero v) (hA := kpFinitePlace_rootsOfUnity_pow v)
      (H := WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) (hc := hc (.inl v))
      (ψ := kpFinitePlaceKernelCharacter hζ v ρ) (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
      (.inr rfl) (Nat.succ_pos r) (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff)
      support (Nat.succ_lt_succ hr) h1
  ext f
  exact kpLinearLiftCharacter_apply hcoeff D μ ht h hl f (by simp [hempty])

end Langlands.KazhdanPatterson
