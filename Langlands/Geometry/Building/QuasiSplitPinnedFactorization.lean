import Langlands.Geometry.Building.QuasiSplitFiniteSeparableExtension

/-! # Pinned split factorization of quasi-split scalar extension -/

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

local notation "b" => algebraBaseMap k ℓ
local notation "c" => algebraBaseMap ℓ K
local notation "d" => algebraBaseMap k K
local notation "Gℓ" => baseChanged k ℓ G
local notation "G_K" => baseChanged k K G
local notation "GℓK" => baseChanged ℓ K Gℓ
local notation "Tℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) P.torus
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange d) P.torus
local notation "TℓK" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange c) Tℓ
local notation "j_K" =>
  (CategoryTheory.Functor.map (GroupScheme.baseChange d) P.inclusion : CommGroupScheme.toGrp T_K ⟶ G_K)
local notation "jℓ" => CategoryTheory.Functor.map (GroupScheme.baseChange b) P.inclusion
local notation "jℓK" =>
  (CategoryTheory.Functor.map (GroupScheme.baseChange c) jℓ : CommGroupScheme.toGrp TℓK ⟶ GℓK)
local notation "e" => torusTowerIso k ℓ K P.torus
local notation "p" => Iso.symm (towerBaseChangeIso k ℓ K G)
local notation "hsq" => towerBaseChangeIso_square k ℓ K P.inclusion
local notation "vℓ" => henselianExtensionValuation hv hH ℓ
local notation "hvℓ" => henselianExtensionValuation_surjective hv hH ℓ
local notation "hHℓ" => henselianExtensionValuation_henselian hv hH ℓ
local notation "vK" => henselianExtensionValuation hv hH K
local notation "Pℓ" => GaloisCompatiblePinningData.baseChangeTower ℓ P
local notation "hjℓ" => baseChangeTower_represents hv hH P B hj C a ha hCa
local notation "hjcℓ" => baseChangeTower_isClosedSubgroup (ℓ := ℓ) P hjc
local notation "sℓ" => (Additive.ofMul (torusCentralizerFactor C.i hjℓ) : C.S ⟶ Tℓ)
local notation "D" => normalizedSplitChevalleyApartment hv hH P
local notation "θ" => quasiSplitFiniteSeparableExtension hv hH P B hj hjc C a ha hCa
local notation "o" => C.chevalleyPoint hvℓ hHℓ Pℓ hjℓ hjcℓ
local notation "oK" => normalizedSplitChevalleyOrigin hvℓ hHℓ Pℓ

private instance affineK : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom d)
  infer_instance

private instance affineℓ : IsAffineHom (Gℓ).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

private instance affineIterated : IsAffineHom (GℓK).X.hom := by
  change IsAffineHom (Limits.pullback.snd (Gℓ).X.hom c)
  infer_instance

private instance monoK : Mono (j_K).hom.hom.left := by
  let : IsClosedImmersion (j_K).hom.hom.left := P.isMaximalTorus_baseChange.2.1
  infer_instance

set_option maxHeartbeats 850000 in
/-- The finite separable extension factors through the normalized split lift of
the target building. The lift has the expected direction and fixedness
properties in the transported split apartment. -/
theorem quasiSplitFiniteSeparableExtension_exists_pinned_factorization
    [hm : Mono (jℓK).hom.hom.left] :
    let A := @KPApartmentData.transport K _ T_K TℓK G_K GℓK j_K jℓK (monoK P) hm
      affineK affineIterated (IntegerValuation.order vK) e p hsq (D)
    ∃ H : C.ReducedBuilding ↪ A.ReducedBuilding,
      @IsGaloisScalarExtension ℓ _ K _ _ vℓ vK Gℓ affineℓ Tℓ jℓ hm
        C sℓ A (henselianRamificationIndex hvℓ hHℓ K) H ∧
      ∀ x : B.ReducedBuilding, H ((θ).embedding x) =
        @KPApartmentData.reducedBuildingTransportEquiv K _ T_K TℓK G_K GℓK j_K jℓK
          (monoK P) hm affineK affineIterated (IntegerValuation.order vK) e p hsq (D)
          (B.pinnedGaloisBuildingExtension hv hH P hj hjc x) := by
  intro A
  let hpin := C.exists_pinnedExtension_of_eq_chevalleyPoint hvℓ hHℓ Pℓ hjℓ hjcℓ vK
    (henselianExtensionValuation_normalized_tower hv hH ℓ K) A
  let H := Classical.choose hpin
  let β := Classical.choose (Classical.choose_spec hpin)
  have hβ := Classical.choose_spec (Classical.choose_spec hpin)
  have hfixed (x : B.Apartment) (σ : K ≃ₐ[k] K) :
      RootFunctionFamily.galoisAction k K P.torus G σ
        (B.pinnedApartmentExtension hv hH P hj hjc x).val =
        (B.pinnedApartmentExtension hv hH P hj hjc x).val := by
    have hx : B.pinnedApartmentExtension hv hH P hj hjc x ∈
        Set.range (B.pinnedApartmentExtension hv hH P hj hjc) := Set.mem_range_self x
    rw [B.range_pinnedApartmentExtension hv hH P hj hjc] at hx
    exact hx σ
  refine ⟨H, ⟨torusCentralizerFactor_comp C.i hjℓ, hβ.1,
    β, hβ.2.1, ?_, ?_⟩, ?_⟩
  · intro x z
    obtain ⟨w, hw⟩ := KPApartmentData.exists_mk_vadd_eq o x
    change x = (rootAnnihilator C.i).mkQ w +ᵥ o at hw
    let u : V C.S →ₗ[ℝ] V TℓK :=
      (henselianRamificationIndex hvℓ hHℓ K : ℝ) • scalarExtensionDirection K sℓ
    let oValue : RootFunctionFamily TℓK GℓK := (oK).val
    have hβ' (l : V C.S) :
        (β ((rootAnnihilator C.i).mkQ l +ᵥ o)).val = u l +ᵥ oValue :=
      hβ.2.2.2.2 l
    rw [hw, vadd_vadd, ← map_add]
    apply KPApartmentData.Apartment.ext
    change (β ((rootAnnihilator C.i).mkQ (z + w) +ᵥ o)).val =
      u z +ᵥ (show RootFunctionFamily TℓK GℓK from
        (β ((rootAnnihilator C.i).mkQ w +ᵥ o)).val)
    rw [hβ', hβ', map_add, add_vadd]
  · intro x σ
    have hx : β x ∈ Set.range β := Set.mem_range_self x
    rw [hβ.2.2.1] at hx
    exact hx σ
  · intro x
    exact scalarExtensionThroughIteratedSplitTower_comp (k := k) (ℓ := ℓ) (K := K) hv hH B
      P.inclusion C (D) (B.pinnedGaloisBuildingExtension hv hH P hj hjc) H
      (B.pinnedApartmentExtension hv hH P hj hjc) β
      (B.pinnedGaloisBuildingExtension_smul hv hH P hj hjc) hβ.1
      (B.pinnedGaloisBuildingExtension_apartment hv hH P hj hjc) hβ.2.1
      hfixed hβ.2.2.1 x

end Langlands.Geometry.Building
