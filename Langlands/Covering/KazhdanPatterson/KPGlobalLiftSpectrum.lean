import Langlands.Covering.KazhdanPatterson.KPSphericalLiftUniqueness
import Langlands.Covering.KazhdanPatterson.KPIsotypicComponentUniqueness
import Langlands.Covering.KazhdanPatterson.KPInvariantSpectralExpansionStatement
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceCenterRoots
import Langlands.Covering.KazhdanPatterson.KPCharacterLiftTransport
import Langlands.Covering.KazhdanPatterson.KPRankTwoLiftTransport
import Langlands.Automorphic.AssociatedGammaPrincipalSeries
import Langlands.Automorphic.CuspidalCommonLocalSupport
import Langlands.Representation.Clifford.CoinductionDescent

/-! # Outside spectra of simultaneous KP lifts -/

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
  {n : ℕ} {e : ∀ v : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion}
  {V : Finset (Global.FinitePlace K)}

local instance {m : ℕ} {v : Global.FinitePlace K} (S : LocalRealization K m v) :
    AddCommGroup S.Space := Submodule.addCommGroup _

/-- The parameter function away from the test set for a spherical cuspidal family. -/
def kpOutsideSpectrum (i : KPSphericalCuspidalFamily n r e V) (w : {v // v ∉ V}) :
    Eigenvalues (r + 1) :=
  i.val.2.eigenvalues w.val (fun hw => w.property (i.property.1 hw))
 
local instance {v : Global.FinitePlace K} (m : ℕ) : TopologicalSpace (FiniteLocalGL K m v) :=
  (padicField v).canonicalGeneralLinearTopology m


set_option maxHeartbeats 1500000 in
private theorem IsCuspidalRealizationLocalComponent.exists_spectrum
    {S : CuspidalOperatorRealization K r} {v : Global.FinitePlace K}
    {W : Type} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (FiniteLocalGL K (r + 1) v) W}
    (h : IsCuspidalRealizationLocalComponent S v π) (hi : π.IsIrreducible)
    {u : SpectralSystem (Global.FinitePlace K) (r + 1)}
    (hu : CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0, 0} S.isoClass u)
    (hv : v ∉ u.exceptional) :
    ∃ A : Correspondence.AutomorphicObject.{0, 0} (padicField v) r.succPNat,
      HasSphericalSpectrum (padicField v) A (u.eigenvalues v hv) ∧
        Nonempty (π.Equiv A.obj.representation) := by
  obtain ⟨P, rfl⟩ := (CuspidalOperatorRealization.IsoClass.hasSpectralSystem_iff S u).mp hu
  have hI : (P.localComponent v).IsIrreducible :=
    (P.presentation.localComponent_isIrreducible_iff P.finiteSlice.nonzero v).mpr
      (P.unramified.irreducible v hv)
  have hA : (P.localComponent v).IsAdmissible :=
    (P.presentation.localComponent_isAdmissible_iff P.finiteSlice.nonzero v).mpr
      (P.unramified.admissible v hv)
  let A := (P.localComponent v).padicObject hI hA
  have hO : HasSphericalHeckeSpectrum (padicField v) A (P.spectralSystem.eigenvalues v hv) :=
    (hasSphericalHeckeSpectrumClass_classOf _ A _).mp
      (((P.localComponent v).hasSphericalHeckeSpectrumClass_iff hI hA _).mpr (P.hasSpectrum v hv))
  refine ⟨A, hasSphericalSpectrum_of_hasSphericalHeckeSpectrum _ A _ hO, ?_⟩
  have := hi
  have : (P.localComponent v).representation.IsIrreducible := hI
  exact CompactSplitting.nonempty_equiv_of_isotypicPart_eq_top π (P.localComponent v).representation
    (CompactSplitting.isotypicPart_eq_top_of_injective_of_eq_top _ _ _
      (S.realization.localSubspaceInclusion v _ (P.localComponent_le_full v))
      (S.realization.localSubspaceInclusion_injective v _ (P.localComponent_le_full v)) h.2)

variable [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  {hc : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K w)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K w))}
  {ρ : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K w)).ker →* rootsOfUnity n K}
  {J : ∀ w : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K w))}
  {hJ : ∀ w ∈ kpNumberFieldTamePlaces (K := K) n,
    J w = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings w)}
  {s : ∀ w : KTheory.NumberFieldPlace K, J w →* (steinbergPushoutCocycle (hc w) (ρ w)).Extension}
  {hs : ∀ w (x : J w), (s w x).right = x.val}

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ w, TopologicalSpace ((D₀).localCocycle w).Extension]
  {ε : rootsOfUnity n K →* ℂˣ} {hε : Function.Injective ε}
  {σ : RationalGL K (r + 1) →* (D₀).cocycle.Extension}
  {ν : Measure (KPAutomorphicQuotient D₀ σ)} {hν : IsKPQuotientRightInvariant D₀ σ ν}
  {X : Submodule ℂ (Lp ℂ 2 ν)}
  (hcoeff : ∀ w : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1 + 1))
      (a b : (placeCompletion K w)ˣ), ρ w (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)
  (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)

include hcoeff he

set_option maxHeartbeats 3500000 in
/-- Two lifts of the same subspace at one finite place have equal attached
spectra when both systems are unramified there. -/
theorem IsKPFinitePlaceGlobalLift.eigenvalues_eq {v : Global.FinitePlace K}
    {S S' : CuspidalOperatorRealization K r}
    {u u' : SpectralSystem (Global.FinitePlace K) (r + 1)}
    (hu : CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0, 0} S.isoClass u)
    (hu' : CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0, 0} S'.isoClass u')
    (hv : v ∉ u.exceptional) (hv' : v ∉ u'.exceptional)
    (h : IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν S X)
    (h' : IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν S' X) :
    u.eigenvalues v hv = u'.eigenvalues v hv' := by
  obtain ⟨Wt, W, _, _, _, _, τt, τ, hiso, hτ, D, hD, hl⟩ := h
  obtain ⟨Wt', W', _, _, _, _, τt', τ', hiso', hτ', D', hD', hl'⟩ := h'
  have hl₂ := hl'.change_split (D' := D) (kpLocalTopology_eq hD' hD)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
    (HeightOneSpectrum.adicAbv K v).Completion (r + 1)
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  obtain ⟨ht, _⟩ := hl.2.2.2
  obtain ⟨ht', _⟩ := hl₂.2.2.2
  obtain ⟨E⟩ := hiso.nonempty_equiv hiso' ht ht'.1 hl.1 hl₂.1
  have surj : Function.Surjective (Matrix.GeneralLinearGroup.map (n := Fin (r + 1))
      (e v).toRingHom) := (generalLinearRingEquiv (r := r+1) (e v)).surjective
  obtain ⟨A, hA, ⟨φ⟩⟩ := hτ.exists_spectrum
    ((Clifford.isIrreducible_comp_iff_of_surjective _ surj τ).mpr hl.2.2.1) hu hv
  obtain ⟨A', hA', ⟨φ'⟩⟩ := hτ'.exists_spectrum
    ((Clifford.isIrreducible_comp_iff_of_surjective _ surj τ').mpr hl₂.2.2.1) hu' hv'
  have : CharZero (HeightOneSpectrum.adicAbv K v).Completion :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  have he₁ : @Continuous _ _ (padicField v).canonicalTopologicalData.topology (inferInstanceAs (TopologicalSpace (HeightOneSpectrum.adicAbv K v).Completion)) (e v) := by
    rw [← completion_topology_eq v]
    exact (he v).1
  have he₂ : @Continuous _ _ (inferInstanceAs (TopologicalSpace (HeightOneSpectrum.adicAbv K v).Completion)) (padicField v).canonicalTopologicalData.topology (e v).symm := by
    rw [← completion_topology_eq v]
    exact (he v).2
  exact IsKPCharacterLift.spherical_spectrum_eq (padicField v) (e v) he₁ he₂
    hl (hl₂.of_equiv_left E.symm) (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_rootsOfUnity_pow v) (.inr rfl)
    (WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ 0 hc ρ hcoeff v) hA hA' φ φ'

set_option maxHeartbeats 1500000 in
/-- The parameter functions of any two simultaneous lifts of the same subspace
agree everywhere outside the test set. -/
theorem kpOutsideSpectrum_eq_of_lifts {i i' : KPSphericalCuspidalFamily n r e V}
    (h : ∀ v ∉ V, IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν i.val.1 X)
    (h' : ∀ v ∉ V, IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν i'.val.1 X) :
    kpOutsideSpectrum i = kpOutsideSpectrum i' := by
  funext w
  exact IsKPFinitePlaceGlobalLift.eigenvalues_eq hcoeff he i.property.2.1 i'.property.2.1
    (fun hv => w.property (i.property.1 hv)) (fun hv => w.property (i'.property.1 hv))
    (h w.val w.property) (h' w.val w.property)

end Langlands.KazhdanPatterson
