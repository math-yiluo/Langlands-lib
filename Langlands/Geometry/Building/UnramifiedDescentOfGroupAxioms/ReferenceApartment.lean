import Langlands.Geometry.Building.UnramifiedApartmentDescentReduction
import Langlands.Geometry.Building.UnramifiedAffineRootRestrictionProof
import Langlands.Geometry.Building.UnramifiedGaloisFixedBuildingPointProof
import Langlands.Geometry.Building.UnramifiedValuationDescentProof

/-! # Descent with a prescribed special reference apartment -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building.UnramifiedBuildingDescent

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "K" => inertiaFixedField F
local notation "G_K" => baseChanged F K G
local notation "b" => algebraBaseMap F K

private instance extendedAffine : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom b)
  infer_instance

/-- Apartment-compatible building descent with the specified upper building and
coefficient action, including the range and affine roots of the apartment map. -/
structure ReferenceApartmentDescent (B : ValuationBuildingData G)
    (C : MaximalUnramified.BuildingData F G_K)
    (Γ : MaximalUnramified.SemilinearApartmentData (G := G) C) where
  embedding : B.ReducedBuilding → C.ReducedBuilding
  apartment : B.Apartment →ᵃ[ℝ] C.Apartment
  injective : Function.Injective embedding
  equivariant : ∀ (g : rationalPoints G) (z : B.ReducedBuilding),
    embedding (g • z) = rationalExtend F K G g • embedding z
  apartment_compatible : ∀ w : B.Apartment,
    embedding (B.apartmentMap w) = C.apartmentMap (apartment w)
  fixed : ∀ (σ : K ≃ₐ[F] K) (z : B.ReducedBuilding),
    Γ.action σ (embedding z) = embedding z
  surjective_fixed : ∀ y : C.ReducedBuilding,
    (∀ σ : K ≃ₐ[F] K, Γ.action σ y = y) → ∃ z, embedding z = y
  special : ∀ z : B.ReducedBuilding, C.IsSpecialPoint (embedding z) → B.IsSpecialPoint z
  roots : AffineRootSystem.restrictedRoots apartment C.affineRoots = B.affineRoots
  torus_units : ∀ w : B.Apartment,
    IsFixedByUnramifiedTorusUnits F B.i (embedding (B.apartmentMap w))
  apartment_injective : Function.Injective apartment
  apartment_range : Set.range apartment =
    {y | ∀ σ : K ≃ₐ[F] K, Γ.action σ (C.apartmentMap y) = C.apartmentMap y}

set_option maxHeartbeats 400000 in
/-- Apartment injectivity reflects Galois fixation of an apartment image. -/
private theorem apartmentGaloisFixed_of_fixed_image
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (iT : T.toGrp ⟶ G)
    (hGK : IsConnectedReductive G_K)
    (hiT : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map iT))
    [Mono ((GroupScheme.baseChange b).map iT).hom.hom.left]
    (A : KPApartmentData (S := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map iT) (IntegerValuation.order (MaximalUnramified.valuation F)))
    (Z : CentralizerDatum (S := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map iT))
    (h6 : IntegerValuation.IsOmegaCompatible (MaximalUnramified.valuation F) A Z)
    (hA : KPApartmentData.GaloisStable F K iT A)
    (hK : Function.Injective A.apartmentMap) (x : A.Apartment)
    (hx : ∀ σ : K ≃ₐ[F] K, (semilinearData iT hGK hiT Z h6 hA).action σ (A.apartmentMap x) =
      A.apartmentMap x) : apartmentGaloisFixed A x := by
  rename_i fieldF valF topF localF affine monoT
  intro σ
  have hσ := hx σ
  have hquot := @semilinearData_action_apply F fieldF valF topF localF G affine T iT hGK
    hiT monoT A Z h6 hA σ (A.apartmentMap x)
  dsimp +instances only [buildingData, IntegerValuationBuildingData.ReducedBuilding] at hσ hquot
  unfold Function.Injective at hK
  let value (z : A.Apartment) := z.val
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances
      have happ := @KPApartmentData.galoisQuotientAction_apartmentMap F K fieldF inferInstance
        inferInstance T G iT monoT affine _ A hA σ x
      have heq := hK (happ.symm.trans (hquot.symm.trans hσ))
      have hval := @KPApartmentData.galoisAction_val F K fieldF inferInstance inferInstance
        T G affine iT monoT _ A hA σ x
      exact hval.symm.trans (congrArg value heq)

set_option maxHeartbeats 400000 in
/-- Carry out apartment-compatible building descent with a prescribed special
`F`-torus and a specified compatible valuation apartment over `K`. -/
theorem referenceApartmentDescent (B : ValuationBuildingData G)
    (hB : ∃ R : B.PolysimplicialRealization, B.SatisfiesBuildingAxiom R)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (iT : T.toGrp ⟶ G)
    (f : B.S ⟶ T) (hf : CommGroupScheme.groupHom f ≫ iT = B.i)
    (hGK : IsConnectedReductive G_K)
    (hiT : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map iT))
    [Mono ((GroupScheme.baseChange b).map iT).hom.hom.left]
    (A : KPApartmentData (S := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map iT) (IntegerValuation.order (MaximalUnramified.valuation F)))
    (Z : CentralizerDatum (S := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map iT))
    (h6 : IntegerValuation.IsOmegaCompatible (MaximalUnramified.valuation F) A Z)
    (hA : KPApartmentData.GaloisStable F K iT A) :
    Nonempty (ReferenceApartmentDescent B (buildingData iT hGK hiT A Z h6)
      (semilinearData iT hGK hiT Z h6 hA)) := by
  rename_i fieldF valF topF localF affine monoT
  have smooth : Smooth G.X.hom := B.isConnectedReductive.smooth
  have hE : RelativeRoot.HasOppositeFactorPairs
      (T := (CommGroupScheme.baseChange b).obj T) ((GroupScheme.baseChange b).map iT) :=
    (RelativeRoot.hasRankOneFactorization_iff_hasOppositeFactorPairs _ hiT.isSplitSubtorus.1).mp
      (rootRankOneFactorization K G_K hGK _ _ hiT)
  have descend := unramifiedValuationDescent
  unfold UnramifiedValuationDescentStatement at descend
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances
      obtain ⟨A₀, Z₀, h6₀, hcar, hinj, hnorm⟩ :=
        @descend F fieldF valF topF localF G B.isConnectedReductive B.S B.i
          B.isMaximalSplitTorus T iT f hf hiT hE A Z h6
  have hA₀ : A₀ = B.apartment :=
    omegaCompatibleApartmentUniqueness F G B.isConnectedReductive B.S B.i B.isMaximalSplitTorus
      B.centralizer A₀ B.apartment (h6₀.of_centralizerDatum B.centralizer) B.isOmegaCompatible
  subst hA₀
  have hcarrier : ∀ ψ : RootFunctionFamily B.S G, ψ ∈ B.apartment.carrier ↔
      ∃ x : A.Apartment, apartmentGaloisFixed A x ∧ ψ = apartmentRestriction hiT hE A B f x := by
    unfold apartmentGaloisFixed apartmentRestriction
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances exact hcar
  have hinjective : ∀ x y : A.Apartment, apartmentGaloisFixed A x → apartmentGaloisFixed A y →
      apartmentRestriction hiT hE A B f x = apartmentRestriction hiT hE A B f y → x = y := by
    unfold apartmentGaloisFixed apartmentRestriction
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances exact hinj
  have hnormalizer : ∀ (n : normalizerPoints B.i) (x : A.Apartment), apartmentGaloisFixed A x →
      ∃ y : A.Apartment, apartmentGaloisFixed A y ∧
        A.apartmentMap y = rationalExtend F K G (n : rationalPoints G) • A.apartmentMap x ∧
        apartmentRestriction hiT hE A B f y = n • apartmentRestriction hiT hE A B f x := by
    unfold apartmentGaloisFixed apartmentRestriction
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances exact hnorm
  have hroots := descentAffineMap_roots_of_unramifiedAffineRootRestriction
    hiT hE A B f hcarrier hinjective hf Z h6 unramifiedAffineRootRestriction
  have injective := maximalUnramifiedApartmentInjective F G_K (buildingData iT hGK hiT A Z h6)
  unfold Function.Injective at injective
  dsimp +instances only [buildingData, IntegerValuationBuildingData.apartmentMap,
    IntegerValuationBuildingData.Apartment, IntegerValuationBuildingData.ReducedBuilding] at injective
  have hK : Function.Injective A.apartmentMap := by
    intro x y h
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances exact injective h
  have fixedBuildingPoint := unramifiedGaloisFixedBuildingPoint
  unfold UnramifiedGaloisFixedBuildingPointStatement at fixedBuildingPoint
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances
      have hfixpt := @fixedBuildingPoint F fieldF valF topF localF G B.isConnectedReductive
        B.S B.i B.isMaximalSplitTorus T iT f hf hiT A Z h6 hA
  let H := @apartmentDescentData F fieldF valF topF localF G affine smooth T iT hiT monoT hE
    A B f hcarrier hinjective hroots hGK Z h6 hA hf hnormalizer
    (by
      intro x w hw a
      unfold apartmentRestriction at hw
      have monoS : Mono B.i.hom.hom.left := mono_of_isMaximalSplitTorus B.isMaximalSplitTorus
      have hS := B.isMaximalSplitTorus.isSplitSubtorus.1
      have hT := hiT.isSplitSubtorus.1
      set_option backward.isDefEq.respectTransparency true in
        with_reducible_and_instances
          exact @filtration_le_comap_sharpFixer_of_torusFieldRestriction F K fieldF
            inferInstance inferInstance G affine B.S T smooth B.i monoS iT f hf monoT
            hS hT hE (IntegerValuation.order (MaximalUnramified.valuation F)) A x (localFieldOrder F)
            B.apartment w hw a)
    hK hB (by
      unfold apartmentGaloisFixed
      set_option backward.isDefEq.respectTransparency true in
        with_reducible_and_instances exact hfixpt)
  change Nonempty (ReferenceApartmentDescent B H.building H.semilinear)
  refine ⟨⟨H.embedding, H.apartment, H.injective, H.equivariant, H.apartment_compatible,
    H.fixed, H.surjective_fixed, H.special, ?_, ?_, ?_, ?_⟩⟩
  · dsimp +instances only [H, apartmentDescentData, buildingData, IntegerValuationBuildingData.affineRoots]
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances exact hroots
  · intro w s hs
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances exact H.torus_units s hs w
  · dsimp +instances only [H, apartmentDescentData]
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances
        exact @descentAffineMap_injective F fieldF valF topF localF G affine smooth T iT monoT
          hiT hE A B f hcarrier hinjective
  · apply Set.ext
    intro x
    dsimp +instances only [H, apartmentDescentData, buildingData, IntegerValuationBuildingData.Apartment] at x
    constructor
    · rintro ⟨w, rfl⟩ σ
      change H.semilinear.action σ (H.building.apartmentMap (H.apartment w)) =
        H.building.apartmentMap (H.apartment w)
      rw [← H.apartment_compatible]
      exact H.fixed σ _
    · intro hx
      dsimp +instances only [H, apartmentDescentData, buildingData,
        IntegerValuationBuildingData.apartmentMap, IntegerValuationBuildingData.ReducedBuilding,
        Set.ofPred] at hx
      change ∀ σ : K ≃ₐ[F] K, _ at hx
      set_option backward.isDefEq.respectTransparency true in
        with_reducible_and_instances
          have hx' := @apartmentGaloisFixed_of_fixed_image F fieldF valF topF localF G affine
            T iT hGK hiT monoT A Z h6 hA hK x hx
      dsimp +instances only [H, apartmentDescentData, descentAffineMap_apply,
        Set.range, Set.ofPred]
      change ∃ w : B.Apartment, _
      set_option backward.isDefEq.respectTransparency true in
        with_reducible_and_instances
          let restriction := @apartmentRestriction F fieldF valF topF localF G affine smooth
            T iT monoT hiT hE A B f
          let fixed := @apartmentGaloisFixed F fieldF valF topF localF G affine T iT monoT A
          let w : B.Apartment := ⟨restriction x, (hcarrier (restriction x)).mpr ⟨x, hx', rfl⟩⟩
          exact ⟨w, @descentPoint_eq F fieldF valF topF localF G affine T iT monoT A B
            fixed restriction hcarrier hinjective x hx' w rfl⟩

end Langlands.Geometry.Building.UnramifiedBuildingDescent
