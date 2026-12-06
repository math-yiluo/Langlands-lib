import Langlands.Geometry.Building.QuasiSplitFiniteSeparableExtension

/-! # The split maps through which the quasi-split scalar extension factors -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building

attribute [local instance] Langlands.GroupScheme.GaloisPinningData.baseChangeIsAffineHom

section FiniteSeparable

variable {k ℓ K : Type u} [Field k] [Field ℓ] [Field K]
  [Algebra k ℓ] [Algebra k K] [Algebra ℓ K] [IsScalarTower k ℓ K]
  [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ] [FiniteDimensional k K] [IsGalois k K]
  [FiniteDimensional ℓ K] [IsGalois ℓ K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (P : GaloisCompatiblePinningData k K G)
  (B : IntegerValuationBuildingData v G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion) (hjc : IsClosedSubgroup P.inclusion)
  (C : IntegerValuationBuildingData (henselianExtensionValuation hv hH ℓ) (baseChanged k ℓ G))
  (a : C.S.toGrp ⟶ ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus).toGrp)
  (ha : IsLargestSplitSubtorus a)
  (hCa : a ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion = C.i)

private instance chartsSourceSmooth : Smooth (baseChanged k ℓ G).X.hom := by
  change Smooth (Limits.pullback.snd G.X.hom (baseMap k ℓ))
  infer_instance
private instance chartsSourceFiniteType :
    LocallyOfFiniteType (baseChanged k ℓ G).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (baseMap k ℓ))
  infer_instance

local notation "hvℓ" => henselianExtensionValuation_surjective hv hH ℓ
local notation "hHℓ" => henselianExtensionValuation_henselian hv hH ℓ
local notation "D" => normalizedSplitChevalleyApartment hv hH P
local notation "e" => torusTowerIso k ℓ K P.torus
local notation "f" => Iso.symm (towerBaseChangeIso k ℓ K G)
local notation "hsq" => towerBaseChangeIso_square k ℓ K P.inclusion
local notation "hjℓ" => baseChangeTower_represents hv hH P B hj C a ha hCa
local notation "hjcℓ" => baseChangeTower_isClosedSubgroup (ℓ := ℓ) P hjc
local notation "Pℓ" => GaloisCompatiblePinningData.baseChangeTower ℓ P

omit [IsScalarTower k ℓ K] [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ] [FiniteDimensional k K]
  [IsGalois k K] [FiniteDimensional ℓ K] [IsGalois ℓ K] [Smooth G.X.hom]
  [LocallyOfFiniteType G.X.hom] in
set_option synthInstance.maxHeartbeats 400000 in
include hjc in
/-- The twice base-changed inclusion of the torus of `P` is a monomorphism. -/
theorem towerIteratedInclusion_mono :
    Mono ((GroupScheme.baseChange (algebraBaseMap ℓ K)).map
      ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion)).hom.hom.left := by
  let : IsClosedImmersion ((GroupScheme.baseChange (algebraBaseMap ℓ K)).map
      ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion)).hom.hom.left :=
    (hjc.baseChange (algebraBaseMap k ℓ)).baseChange (algebraBaseMap ℓ K)
  infer_instance

omit [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ] [FiniteDimensional ℓ K] [IsGalois ℓ K]
  [Smooth G.X.hom] in
/-- Every image point of the pinned apartment chart is Galois fixed. -/
theorem pinnedApartmentExtension_galoisFixed (x : B.Apartment) (σ : K ≃ₐ[k] K) :
    RootFunctionFamily.galoisAction k K P.torus G σ
        (B.pinnedApartmentExtension hv hH P hj hjc x).val =
      (B.pinnedApartmentExtension hv hH P hj hjc x).val := by
  have hx : B.pinnedApartmentExtension hv hH P hj hjc x ∈
      Set.range (B.pinnedApartmentExtension hv hH P hj hjc) := Set.mem_range_self x
  rw [B.range_pinnedApartmentExtension hv hH P hj hjc] at hx
  exact hx σ

include B hj hjc a ha hCa in
/-- The split map over `ℓ` used by `quasiSplitFiniteSeparableExtension`: an injective
equivariant map from the building of `C` into the tower transport of the normalized split
apartment of `P`, with its apartment chart. -/
theorem exists_towerSplitMap
    [Mono ((GroupScheme.baseChange (algebraBaseMap ℓ K)).map
      ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion)).hom.hom.left] :
    ∃ (H : C.ReducedBuilding ↪ ((D).transport e f hsq).ReducedBuilding)
      (β : C.Apartment → ((D).transport e f hsq).Apartment),
      (∀ (g : rationalPoints (baseChanged k ℓ G)) (x : C.ReducedBuilding),
        H (g • x) = rationalExtend ℓ K (baseChanged k ℓ G) g • H x) ∧
      (∀ y : C.Apartment, H (C.apartmentMap y) = ((D).transport e f hsq).apartmentMap (β y)) ∧
      Set.range β = {y | ∀ σ : K ≃ₐ[ℓ] K,
        RootFunctionFamily.galoisAction ℓ K
          ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus) (baseChanged k ℓ G)
          σ y.val = y.val} ∧
      (β (C.chevalleyPoint hvℓ hHℓ (Pℓ) hjℓ hjcℓ)).val =
        (normalizedSplitChevalleyOrigin hvℓ hHℓ (Pℓ)).val ∧
      ∀ w : V C.S, (β ((rootAnnihilator C.i).mkQ w +ᵥ C.chevalleyPoint hvℓ hHℓ (Pℓ) hjℓ hjcℓ)).val =
        ((henselianRamificationIndex hvℓ hHℓ K : ℝ) •
            scalarExtensionDirection K
              (Additive.ofMul (torusCentralizerFactor C.i hjℓ) : C.S ⟶ (Pℓ).torus) w) +ᵥ
          (normalizedSplitChevalleyOrigin hvℓ hHℓ (Pℓ)).val :=
  C.exists_pinnedExtension_of_eq_chevalleyPoint hvℓ hHℓ (Pℓ) hjℓ hjcℓ _
    (henselianExtensionValuation_normalized_tower hv hH ℓ K) _

/-- **The factorization of the quasi-split scalar extension.** The embedding of
`quasiSplitFiniteSeparableExtension` composed with the split map over `ℓ` of
`exists_towerSplitMap` (the map chosen in its construction) is the pinned map over `k`,
carried to the iterated base change. -/
theorem quasiSplitFiniteSeparableExtension_factorization :
    haveI := towerIteratedInclusion_mono (ℓ := ℓ) P hjc
    ∃ (H : C.ReducedBuilding ↪ ((D).transport e f hsq).ReducedBuilding)
      (β : C.Apartment → ((D).transport e f hsq).Apartment),
      (∀ (g : rationalPoints (baseChanged k ℓ G)) (x : C.ReducedBuilding),
        H (g • x) = rationalExtend ℓ K (baseChanged k ℓ G) g • H x) ∧
      (∀ y : C.Apartment, H (C.apartmentMap y) = ((D).transport e f hsq).apartmentMap (β y)) ∧
      Set.range β = {y | ∀ σ : K ≃ₐ[ℓ] K,
        RootFunctionFamily.galoisAction ℓ K
          ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus) (baseChanged k ℓ G)
          σ y.val = y.val} ∧
      (β (C.chevalleyPoint hvℓ hHℓ (Pℓ) hjℓ hjcℓ)).val =
        (normalizedSplitChevalleyOrigin hvℓ hHℓ (Pℓ)).val ∧
      (∀ w : V C.S, (β ((rootAnnihilator C.i).mkQ w +ᵥ C.chevalleyPoint hvℓ hHℓ (Pℓ) hjℓ hjcℓ)).val =
        ((henselianRamificationIndex hvℓ hHℓ K : ℝ) •
            scalarExtensionDirection K
              (Additive.ofMul (torusCentralizerFactor C.i hjℓ) : C.S ⟶ (Pℓ).torus) w) +ᵥ
          (normalizedSplitChevalleyOrigin hvℓ hHℓ (Pℓ)).val) ∧
      ∀ x : B.ReducedBuilding,
        H ((quasiSplitFiniteSeparableExtension hv hH P B hj hjc C a ha hCa).embedding x) =
          (D).reducedBuildingTransportEquiv e f hsq (B.pinnedGaloisBuildingExtension hv hH P hj hjc x) := by
  have := towerIteratedInclusion_mono (ℓ := ℓ) P hjc
  have h0 := exists_towerSplitMap hv hH P B hj hjc C a ha hCa
  have hspec := Classical.choose_spec (Classical.choose_spec h0)
  refine ⟨Classical.choose h0, Classical.choose (Classical.choose_spec h0), hspec.1, hspec.2.1,
    hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2, fun x => ?_⟩
  exact scalarExtensionThroughIteratedSplitTower_comp (k := k) (ℓ := ℓ) (K := K) hv hH B
    P.inclusion C D (B.pinnedGaloisBuildingExtension hv hH P hj hjc) (Classical.choose h0)
    (B.pinnedApartmentExtension hv hH P hj hjc) (Classical.choose (Classical.choose_spec h0))
    (B.pinnedGaloisBuildingExtension_smul hv hH P hj hjc) hspec.1
    (B.pinnedGaloisBuildingExtension_apartment hv hH P hj hjc) hspec.2.1
    (pinnedApartmentExtension_galoisFixed hv hH P B hj hjc) hspec.2.2.1 x

end FiniteSeparable

end Langlands.Geometry.Building
