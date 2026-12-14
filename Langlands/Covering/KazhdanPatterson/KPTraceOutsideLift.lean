import Langlands.Covering.KazhdanPatterson.KPTraceSatakeFamily
import Langlands.Covering.KazhdanPatterson.KPGlobalLiftSpectrum
import Langlands.Representation.Unramified.SphericalHeckeSpectrumDeterminationProof

/-! # Spherical character lifts in the selected outside fibre -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Global GeneralLinear Automorphic NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity CompletionPadic Langlands.Unramified
open CompactSplitting

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  {V : Finset (Global.FinitePlace K)}

private local instance {m : ℕ} {v : Global.FinitePlace K} (S : LocalRealization K m v) :
    AddCommGroup S.Space := Submodule.addCommGroup _
private local instance {v : Global.FinitePlace K} (m : ℕ) : TopologicalSpace (FiniteLocalGL K m v) :=
  (padicField v).canonicalGeneralLinearTopology m

set_option maxHeartbeats 1800000 in
/-- A spherical model with the prescribed spectrum realizes the local component
of the given cuspidal representation. -/
theorem IsCuspidalRealizationLocalComponent.of_sphericalHeckeSpectrum
    {S : CuspidalOperatorRealization K r} {v : Global.FinitePlace K}
    {W : Type} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (FiniteLocalGL K (r + 1) v) W}
    {u : SpectralSystem (Global.FinitePlace K) (r + 1)}
    (hu : CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0, 0} S.isoClass u)
    (hv : v ∉ u.exceptional)
    {A : Correspondence.AutomorphicObject.{0, 0} (padicField v) r.succPNat}
    (hA : HasSphericalHeckeSpectrum (padicField v) A (u.eigenvalues v hv))
    (e : π.Equiv A.obj.representation) : IsCuspidalRealizationLocalComponent S v π := by
  obtain ⟨P, rfl⟩ := (CuspidalOperatorRealization.IsoClass.hasSpectralSystem_iff S u).mp hu
  have hI : (P.localComponent v).IsIrreducible :=
    (P.presentation.localComponent_isIrreducible_iff P.finiteSlice.nonzero v).mpr
      (P.unramified.irreducible v hv)
  have hD : (P.localComponent v).IsAdmissible :=
    (P.presentation.localComponent_isAdmissible_iff P.finiteSlice.nonzero v).mpr
      (P.unramified.admissible v hv)
  let B := (P.localComponent v).padicObject hI hD
  have hB : HasSphericalHeckeSpectrum (padicField v) B (P.spectralSystem.eigenvalues v hv) :=
    (hasSphericalHeckeSpectrumClass_classOf _ B _).mp
      (((P.localComponent v).hasSphericalHeckeSpectrumClass_iff hI hD _).mpr (P.hasSpectrum v hv))
  obtain ⟨d⟩ := sphericalHeckeSpectrumDetermination _ _ _ A B _ hA hB
  let E : π.Equiv (P.localComponent v).representation := e.trans d
  let f := (S.realization.localSubspaceInclusion v _ (P.localComponent_le_full v)).comp
    E.toIntertwiningMap
  have hf : f.toLinearMap ≠ 0 := by
    obtain ⟨x, _, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB.1
    have hi : Function.Injective f.toLinearMap :=
      (S.realization.localSubspaceInclusion_injective v _ (P.localComponent_le_full v)).comp E.injective
    intro h
    have hz : E.symm x = 0 := hi (by rw [h]; rfl)
    exact hx (E.symm.injective (hz.trans (map_zero E.symm.toLinearEquiv).symm))
  have : S.realization.IsIrreducible := S.irreducible
  refine ⟨⟨f, hf⟩, S.realization.isotypicPart_eq_top_of_ne_bot v π ?_⟩
  intro h
  exact hf (LinearMap.range_eq_bot.mp (le_bot_iff.mp ((range_le_isotypicPart _ _ f).trans h.le)))

variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ (r + 1) c)
  (e : ∀ v : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)

/-- At one finite place, a character lift to a spherical linear model with
specified Satake parameter. No global linear realization is required. -/
def kpTraceSphericalLift (v : Global.FinitePlace K) (a : Eigenvalues (r + 1)) :
    letI := C.topology
    ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
    (_ : IsKPQuotientRightInvariant _ _ ν) (_ : Submodule ℂ (Lp ℂ 2 ν)), Prop :=
  letI := C.topology
  fun ν hν X =>
  ∃ (Wt W : Type) (_ : AddCommGroup Wt) (_ : Module ℂ Wt) (_ : AddCommGroup W) (_ : Module ℂ W)
    (τt : Representation ℂ (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension Wt)
    (τ : Representation ℂ (GeneralLinear (r + 1) (HeightOneSpectrum.adicAbv K v).Completion) W),
    IsKPL2RightTranslationIsotypic ν hν τt
      (kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs) X ∧
    IsKPFinitePlaceLocalLift hζ v c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property τt τ ∧
    ∃ A : Correspondence.AutomorphicObject.{0, 0} (padicField v) r.succPNat,
      HasSphericalHeckeSpectrum (padicField v) A a ∧
      Nonempty (Representation.Equiv (τ.comp (Matrix.GeneralLinearGroup.map (e v).toRingHom))
        A.obj.representation)

set_option maxHeartbeats 2000000 in
/-- On the selected character fibre the spherical lifts give the outside
lifting relation for the prescribed realization. -/
theorem kpTraceSphericalLift.outside {J : Type}
    (u : J → {v // v ∉ V} → Eigenvalues (r + 1)) (j : J)
    (S : CuspidalOperatorRealization K r) (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (i : kpTraceLinearIndex r V) (hi : i.val = PositiveRankCuspidalClass.ofFixedRank S.isoClass)
    (hj : ∀ w, kpTraceSatakeFamily u (.inr j) w = kpTraceSatakeFamily u (.inl i) w) :
    letI := C.topology
    ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
    (hν : IsKPQuotientRightInvariant _ _ ν) (X : Submodule ℂ (Lp ℂ 2 ν))
    (_ : ∀ w : {v // v ∉ V}, kpTraceSphericalLift C e w.val (u j w) ν hν X),
    ∀ v ∉ V, IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property e ν hν S X := by
  let := C.topology
  intro ν hν X h
  have hp := (kpTraceSatakeFamily.fiber_iff u i j).mp hj
  have hs := i.property
  change KPLinearSupport r V i.val at hs
  rw [hi] at hs
  obtain ⟨T, ht, _, s, hv, ht'⟩ := hs
  rw [PositiveRankCuspidalClass.ofFixedRank_injective r ht] at ht'
  change u j = kpLinearParameters r V i.val at hp
  rw [hi, kpLinearParameters_apply S hS s hv ht'] at hp
  intro v hv'
  obtain ⟨Wt, W, _, _, _, _, τt, τ, hiso, hl, A, ha, ⟨φ⟩⟩ := h ⟨v, hv'⟩
  rw [hp] at ha
  exact ⟨Wt, W, _, _, _, _, τt, τ, hiso,
    IsCuspidalRealizationLocalComponent.of_sphericalHeckeSpectrum ht'
      (fun hw => hv' (hv hw)) ha φ, hl⟩

end Langlands.KazhdanPatterson
