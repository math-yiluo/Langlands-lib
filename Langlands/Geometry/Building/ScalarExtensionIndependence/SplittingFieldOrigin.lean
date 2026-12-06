import Langlands.Geometry.Building.ScalarExtensionIndependence.PinnedSplitBuildingData

/-! # The Chevalley point over an intermediate splitting field is Galois fixed -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.SU3Root

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

attribute [local instance] Langlands.GroupScheme.GaloisPinningData.baseChangeIsAffineHom

variable {k K L : Type u} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
  [FiniteDimensional k K] [IsGalois k K] [FiniteDimensional k L] [IsGalois k L]
  [FiniteDimensional K L] [IsGalois K L]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring)
  (P : GaloisCompatiblePinningData k K G) (Q : GaloisCompatiblePinningData k L G)
  (B : IntegerValuationBuildingData v G)
  (hjP : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
  (hjQ : (torusCentralizer B.i).IsRepresentedBy Q.inclusion) (hjcQ : IsClosedSubgroup Q.inclusion)
  (a : (pinnedSplitBuildingData hv hH P B hjP).S.toGrp ⟶
    ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj Q.torus).toGrp)
  (ha : IsLargestSplitSubtorus a)
  (hCa : a ≫ (GroupScheme.baseChange (algebraBaseMap k K)).map Q.inclusion =
    (pinnedSplitBuildingData hv hH P B hjP).i)

local notation "C'" => pinnedSplitBuildingData hv hH P B hjP
local notation "hvK" => henselianExtensionValuation_surjective hv hH K
local notation "hHK" => henselianExtensionValuation_henselian hv hH K
local notation "QK" => GaloisCompatiblePinningData.baseChangeTower K Q
local notation "hjK" => baseChangeTower_represents hv hH Q B hjQ (C') a ha hCa
local notation "hjcK" => baseChangeTower_isClosedSubgroup (ℓ := K) Q hjcQ

include hjQ hjcQ ha hCa in
/-- The normalized split point of the restricted pinning is the tower transport of the
normalized split point of `Q`. -/
theorem normalizedSplitChevalleyOrigin_baseChangeTower :
    (normalizedSplitChevalleyOrigin hvK hHK (QK)).val =
      RootFunctionFamily.transportEquiv (torusTowerIso k K L Q.torus)
        (towerBaseChangeIso k K L G).symm (normalizedSplitChevalleyOrigin hv hH Q).val := by
  have := towerIteratedInclusion_mono (ℓ := K) Q hjcQ
  obtain ⟨H, β, _, hchart, _, hβo, _, hcomp⟩ :=
    quasiSplitFiniteSeparableExtension_factorization hv hH Q B hjQ hjcQ (C') a ha hCa
  have hθ := quasiSplitFiniteSeparableExtension_chevalleyPoint hv hH Q B hjQ hjcQ (C') a ha hCa
  have h1 := hcomp (B.apartmentMap (B.chevalleyPoint hv hH Q hjQ hjcQ))
  rw [hθ, hchart, B.pinnedGaloisBuildingExtension_origin hv hH Q hjQ hjcQ,
    KPApartmentData.reducedBuildingTransportEquiv_apartmentMap] at h1
  have hG : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap K L)).obj
      (baseChanged k K G)) := (QK).pinning.isConnectedReductive
  have hi := (QK).isMaximalTorus_baseChange.isMaximalSplitTorus (QK).isSplitTorus_baseChange
  have h2 := KPApartmentData.apartmentMap_injective _ hG hi h1
  rw [← hβo, h2, KPApartmentData.apartmentTransportEquiv_val]

end Langlands.Geometry.Building

namespace Langlands.Geometry.Building

attribute [local instance] Langlands.GroupScheme.GaloisPinningData.baseChangeIsAffineHom

variable {k K L : Type u} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
  [FiniteDimensional k K] [IsGalois k K] [FiniteDimensional k L] [IsGalois k L]
  [FiniteDimensional K L] [IsGalois K L]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring)
  (P : GaloisCompatiblePinningData k K G)
  (B : IntegerValuationBuildingData v G)
  (hjP : (torusCentralizer B.i).IsRepresentedBy P.inclusion) (hjcP : IsClosedSubgroup P.inclusion)
  (hTL : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj P.torus).toGrp)
  (a : (pinnedSplitBuildingData hv hH P B hjP).S.toGrp ⟶
    ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj
      (freshPinning P B hjP L hjcP hTL).torus).toGrp)
  (ha : IsLargestSplitSubtorus a)
  (hCa : a ≫ (GroupScheme.baseChange (algebraBaseMap k K)).map
      (freshPinning P B hjP L hjcP hTL).inclusion =
    (pinnedSplitBuildingData hv hH P B hjP).i)

local notation "C'" => pinnedSplitBuildingData hv hH P B hjP
local notation "Q" => freshPinning P B hjP L hjcP hTL
local notation "hvK" => henselianExtensionValuation_surjective hv hH K
local notation "hHK" => henselianExtensionValuation_henselian hv hH K
local notation "QK" => GaloisCompatiblePinningData.baseChangeTower K (Q)
local notation "hjK" => baseChangeTower_represents hv hH (Q) B hjP (C') a ha hCa
local notation "hjcK" => baseChangeTower_isClosedSubgroup (ℓ := K) (Q) hjcP

/-- The Chevalley point of the restricted fresh pinning over `K`, after scaling by the
ramification index of `L/K`, is the restriction to `K` of the normalized split point of the
fresh pinning over `L`. -/
theorem scaleTop_chevalleyPoint_baseChangeTower
    (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj P.torus))
    (g : rationalPoints (baseChanged k K G)) :
    scaleTop (henselianRamificationIndex hvK hHK L : ℝ)
        (((C').chevalleyPoint hvK hHK (QK) hjK hjcK).val χ g) =
      towerFieldRestrict P.torus G (normalizedSplitChevalleyOrigin hv hH (Q)).val χ g := by
  have hnorm := normalizedSplitChevalleyOrigin_baseChangeTower hv hH P (Q) B hjP hjP hjcP a ha hCa
  have hmono : Mono ((GroupScheme.baseChange (algebraBaseMap k K)).map P.inclusion).hom.hom.left := by
    let : IsClosedImmersion ((GroupScheme.baseChange (algebraBaseMap k K)).map
      P.inclusion).hom.hom.left := hjcP.baseChange (algebraBaseMap k K)
    infer_instance
  have hs : torusCentralizerFactor (C').i hjK = 𝟙 _ := by
    apply Grp.hom_ext
    apply Over.OverMorphism.ext
    apply (cancel_mono ((GroupScheme.baseChange (algebraBaseMap k K)).map
      P.inclusion).hom.hom.left).mp
    have h := congrArg (fun q => q.hom.hom.left) (torusCentralizerFactor_comp (C').i hjK)
    exact h.trans (Category.id_comp _).symm
  have hs' : (Additive.ofMul (torusCentralizerFactor (C').i hjK) : (C').S ⟶ (QK).torus) = 𝟙 _ := by
    rw [hs]
    rfl
  rw [IntegerValuationBuildingData.chevalleyPoint_val]
  unfold IntegerValuationBuildingData.chevalleyRootFunctionFamily
    torusFieldRestrictedRootFunctionFamily
  have hmap : (CommGroupScheme.baseChange (algebraBaseMap K L)).map
      (Additive.ofMul (torusCentralizerFactor (C').i hjK) : (C').S ⟶ (QK).torus) = 𝟙 _ := by
    rw [hs']
    exact CategoryTheory.Functor.map_id _ _
  rw [RootFunctionFamily.fieldRestrict_apply, hmap]
  erw [torusRestrictedRootFunctionFamily_id]
  rw [ ← normalizedSplitChevalleyOrigin_scale hvK hHK (QK), hnorm]
  rfl

omit [FiniteDimensional K L] [IsGalois K L] [Smooth G.X.hom] [Algebra K L] [IsScalarTower k K L]
  [FiniteDimensional k K] [IsGalois k K] in
/-- The normalized split point of the fresh pinning over `L` is fixed by `Aut_k(L)`. -/
theorem galoisAction_normalizedSplitChevalleyOrigin_freshPinning (σ : L ≃ₐ[k] L) :
    RootFunctionFamily.galoisAction k L P.torus G σ (normalizedSplitChevalleyOrigin hv hH (Q)).val =
      (normalizedSplitChevalleyOrigin hv hH (Q)).val := by
  apply RootFunctionFamily.ext
  intro χ g
  rw [RootFunctionFamily.galoisAction_apply, normalizedSplitChevalleyOrigin_scale,
    normalizedSplitChevalleyOrigin_scale]
  congr 1
  exact congrArg (fun φ : RootFunctionFamily _ _ => φ χ g)
    (galoisAction_henselianSplitChevalleyOrigin hv hH (Q) σ)

/-- **The Chevalley point over an intermediate splitting field is Galois fixed.** The Chevalley
point in `pinnedSplitBuildingData` of the restriction to `K` of the fresh pinning over `L` is
fixed by `Aut_k(K)`. -/
theorem galoisAction_chevalleyPoint_baseChangeTower (τ : K ≃ₐ[k] K) :
    RootFunctionFamily.galoisAction k K P.torus G τ ((C').chevalleyPoint hvK hHK (QK) hjK hjcK).val =
      ((C').chevalleyPoint hvK hHK (QK) hjK hjcK).val := by
  have he : (0 : ℝ) < (henselianRamificationIndex hvK hHK L : ℝ) := by
    exact_mod_cast (henselianRamificationIndex_spec hvK hHK L).1
  apply RootFunctionFamily.ext
  intro χ g
  rw [RootFunctionFamily.galoisAction_apply]
  apply (scaleTop_strictMono he).injective
  rw [scaleTop_chevalleyPoint_baseChangeTower hv hH P B hjP hjcP hTL a ha hCa,
    scaleTop_chevalleyPoint_baseChangeTower hv hH P B hjP hjcP hTL a ha hCa]
  have hfix := galoisAction_towerFieldRestrict_of_fixed P.torus G
    (normalizedSplitChevalleyOrigin hv hH (Q)).val
    (galoisAction_normalizedSplitChevalleyOrigin_freshPinning hv hH P B hjP hjcP hTL) τ
  exact congrArg (fun φ : RootFunctionFamily _ _ => φ χ g) hfix

end Langlands.Geometry.Building
