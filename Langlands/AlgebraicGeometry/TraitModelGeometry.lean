import Langlands.AlgebraicGeometry.LocalDomainIntegralComponents
import Langlands.AlgebraicGeometry.EtaleNormalLocallyIrreducible
import Langlands.AlgebraicGeometry.SmoothNormalDomainStalks
import Langlands.AlgebraicGeometry.Picard.DiscreteValuationRingSelfProductLineBundleExtensionProof
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.DedekindDomain.Dvr

/-! # Geometry of models over the spectrum of a domain

Let `𝒳 ⟶ Spec O` be a universally open morphism (for instance a flat morphism locally of finite
presentation) over a domain `O` with fraction field `K`, whose generic fibre is `X`. Then the
generic fibre is dense in `𝒳`. If moreover `X` is connected and `𝒳` is locally Noetherian with
domain stalks, then `𝒳` is irreducible. For a nonzero prime `v` of a Dedekind domain, the
localization at `v` is a discrete valuation ring and its generic point is an open immersion.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace

namespace Langlands.AlgebraicGeometry.TraitModel

open EtaleNormalLocallyIrreducible

/-- A locally Noetherian scheme with domain stalks has, around each point, an open irreducible
neighbourhood: an irreducible component of a Noetherian affine open neighbourhood. -/
theorem isLocallyPreirreducible_of_stalk_isDomain {X : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x)) : IsLocallyPreirreducible X := by
  intro x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let V : X.Opens := U
  have : IsAffine V.toScheme := hU
  have : IsNoetherian V.toScheme := { }
  have hU' : ∀ y : V.toScheme, IsDomain (V.toScheme.presheaf.stalk y) := fun y => by
    have := hX y.1
    exact (V.stalkIso y).commRingCatIsoToRingEquiv.toMulEquiv.isDomain
  let y : V.toScheme := ⟨x, hxU⟩
  let C : irreducibleComponents V.toScheme :=
    ⟨irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y⟩
  have hCo : IsOpen C.val := isOpen_irreducibleComponent_of_stalk_isDomain hU' C
  refine ⟨V.ι '' C.val, V.ι.isOpenEmbedding.isOpenMap _ hCo, ⟨y, mem_irreducibleComponent, rfl⟩,
    ?_⟩
  exact (isIrreducible_irreducibleComponent.image _ V.ι.continuous.continuousOn).isPreirreducible

variable {O K : Type u} [CommRing O] [Field K] [Algebra O K] [IsFractionRing O K]

/-- The generic point of the spectrum of a domain lies in every nonempty open subset. -/
theorem specMap_fractionRing_mem_of_isOpen (z : Spec (CommRingCat.of K))
    {W : Set (Spec (CommRingCat.of O))} (hW : IsOpen W) (hne : W.Nonempty) :
    Spec.map (CommRingCat.ofHom (algebraMap O K)) z ∈ W := by
  obtain ⟨w, hw⟩ := hne
  have hz : (Spec.map (CommRingCat.ofHom (algebraMap O K)) z).asIdeal = ⊥ := by
    have hz' : (show PrimeSpectrum K from z).asIdeal = ⊥ :=
      (Ideal.eq_bot_or_top _).resolve_right z.2.ne_top
    change Ideal.comap _ (show PrimeSpectrum K from z).asIdeal = ⊥
    rw [hz']
    exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective O K)
  have hle : (show PrimeSpectrum O from Spec.map (CommRingCat.ofHom (algebraMap O K)) z) ≤
      (show PrimeSpectrum O from w) := by
    change (Spec.map (CommRingCat.ofHom (algebraMap O K)) z).asIdeal ≤ _
    rw [hz]
    exact bot_le
  exact (PrimeSpectrum.le_iff_specializes _ _).mp hle |>.mem_open hW hw

variable {X 𝒳 : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of K)}
  {f : 𝒳 ⟶ Spec (CommRingCat.of O)} {j : X ⟶ 𝒳}

/-- Over a domain, the generic fibre of a universally open morphism is dense. -/
theorem dense_range_of_isPullback [UniversallyOpen f]
    (h : IsPullback j p f (Spec.map (CommRingCat.ofHom (algebraMap O K)))) :
    Dense (Set.range j) := by
  rw [dense_iff_inter_open]
  rintro W hW ⟨w, hw⟩
  have z : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  obtain ⟨w', hw', hw'z⟩ := specMap_fractionRing_mem_of_isOpen (O := O) z
    (f.isOpenMap W hW) ⟨f w, w, hw, rfl⟩
  obtain ⟨t, ht, -⟩ := Scheme.Pullback.exists_preimage_pullback w' z hw'z
  refine ⟨w', hw', h.isoPullback.inv t, ?_⟩
  rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst, ht]

/-- A model over a domain that is universally open, locally Noetherian with domain stalks and
has a connected generic fibre is irreducible. -/
theorem irreducibleSpace_of_isPullback [UniversallyOpen f] [IsLocallyNoetherian 𝒳]
    [ConnectedSpace X] (h𝒳 : ∀ x : 𝒳, IsDomain (𝒳.presheaf.stalk x))
    (h : IsPullback j p f (Spec.map (CommRingCat.ofHom (algebraMap O K)))) :
    IrreducibleSpace 𝒳 := by
  have hd := dense_range_of_isPullback h
  have hc : _root_.IsConnected (Set.range j) := isConnected_range j.continuous
  have : ConnectedSpace 𝒳 := by
    rw [connectedSpace_iff_univ, ← hd.closure_eq]
    exact hc.closure
  exact irreducibleSpace_of_connectedSpace (isLocallyPreirreducible_of_stalk_isDomain h𝒳)

end TraitModel

section Dedekind

variable {R : Type u} [CommRing R] [IsDedekindDomain R] (K : Type u) [Field K] [Algebra R K]
  [IsFractionRing R K] (v : IsDedekindDomain.HeightOneSpectrum R)

/-- The localization of a Dedekind domain at a nonzero prime, as a valuation subring of the
fraction field, is a discrete valuation ring. -/
instance isDiscreteValuationRing_valuationSubringAtPrime :
    IsDiscreteValuationRing (v.valuationSubringAtPrime K) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R v.ne_bot _

/-- The generic point of the localization at a nonzero prime is an open immersion. -/
theorem isOpenImmersion_valuationSubringAtPrime_generic :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (v.valuationSubringAtPrime K) K))) :=
  isOpenImmersion_spec_fractionRing_of_dvr _ K

/-- An element of the Dedekind domain outside the prime becomes a unit in the localization. -/
theorem isUnit_algebraMap_valuationSubringAtPrime {r : R} (hr : r ∉ v.asIdeal) :
    IsUnit (algebraMap R (v.valuationSubringAtPrime K) r) :=
  IsLocalization.map_units (M := v.asIdeal.primeCompl) _ ⟨r, hr⟩

end Dedekind

end Langlands.AlgebraicGeometry
