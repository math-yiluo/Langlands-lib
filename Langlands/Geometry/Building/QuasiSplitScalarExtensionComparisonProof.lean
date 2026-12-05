import Langlands.Geometry.Building.QuasiSplitScalarExtensionComparisonStatement
import Langlands.Geometry.Building.IdentityBuildingExtension
import Langlands.Geometry.Building.Admissible.IsomorphismProof
import Langlands.Geometry.Building.Admissible.ScalarExtensionProof
import Langlands.Geometry.Building.CrossTorusComposition
import Langlands.Geometry.Building.Admissible.ScalarExtensionChevalleyParity
import Langlands.Geometry.Building.TameDescent.UpperGroupComparison
import Langlands.GroupScheme.Rational.RootReflectionExistenceProof
import Langlands.GroupScheme.Rational.MaximalSplitTorusFieldIso
import Langlands.GroupScheme.Torus.LargestSplitGaloisFixed

/-! # Comparison of the quasi-split building extensions -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace Langlands.GroupScheme.SU3Root

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 360000

namespace Langlands.Geometry.Building

private instance {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged k ℓ G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap k ℓ))
  infer_instance

section FamilyChart

variable {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ] [FiniteDimensional k ℓ]
  [Algebra.IsSeparable k ℓ]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (B : IntegerValuationBuildingData v G)
  (Z : TorusCentralizerTorusData B.i) (hG : IsQuasiSplit G)

local notation "E" => quasiSplitScalarExtensions hv hH Z hG
local notation "b" => algebraBaseMap k ℓ
local notation "Sℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) B.S

private theorem affine_chart_of_origin {C : IntegerValuationBuildingData
    (henselianExtensionValuation hv hH ℓ) (baseChanged k ℓ G)}
    (F : B.ReducedBuilding → C.ReducedBuilding)
    (o : B.Apartment) (p : C.Apartment) (L : V B.S →ₗ[ℝ] V C.S)
    (hF : ∀ w : V B.S, F (B.apartmentMap ((rootAnnihilator B.i).mkQ w +ᵥ o)) =
      C.apartmentMap ((rootAnnihilator C.i).mkQ (L w) +ᵥ p)) :
    ∃ α : B.Apartment → C.Apartment,
      (∀ x, F (B.apartmentMap x) = C.apartmentMap (α x)) ∧
      ∀ (x : B.Apartment) (w : V B.S),
        α ((rootAnnihilator B.i).mkQ w +ᵥ x) =
          (rootAnnihilator C.i).mkQ (L w) +ᵥ α x := by
  have hrepr (x : B.Apartment) :
      ∃ w : V B.S, x = (rootAnnihilator B.i).mkQ w +ᵥ o := by
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (x -ᵥ o)
    exact ⟨w, by rw [Submodule.mkQ_apply, hw, vsub_vadd]⟩
  have hchart (x : B.Apartment) : ∃ y : C.Apartment, F (B.apartmentMap x) = C.apartmentMap y := by
    obtain ⟨w, rfl⟩ := hrepr x
    exact ⟨_, hF w⟩
  choose α hα using hchart
  have h₀ (w : V B.S) :
      α ((rootAnnihilator B.i).mkQ w +ᵥ o) = (rootAnnihilator C.i).mkQ (L w) +ᵥ p :=
    C.apartment.apartmentMap_injective C.isConnectedReductive C.isMaximalSplitTorus
      ((hα _).symm.trans (hF w))
  refine ⟨α, hα, fun x w => ?_⟩
  obtain ⟨v, rfl⟩ := hrepr x
  rw [← add_vadd, ← map_add, h₀, h₀, map_add L, map_add, add_vadd]

private def HasSplitChart (F : FiniteSeparableBuildingExtension B ℓ) : Prop :=
    ∀ (s₀ : Sℓ ⟶ F.target.S),
    CommGroupScheme.groupHom s₀ ≫ F.target.i = (GroupScheme.baseChange b).map B.i →
    ∃ α : B.Apartment → F.target.Apartment,
      (∀ x, F.embedding (B.apartmentMap x) = F.target.apartmentMap (α x)) ∧
      ∀ (x : B.Apartment) (w : V B.S),
        α ((rootAnnihilator B.i).mkQ w +ᵥ x) =
          (rootAnnihilator F.target.i).mkQ ((F.ramificationIndex : ℝ) •
            cocharacterMapReal s₀
              (splitCocharacterBaseChange (K := ℓ) B.S B.isMaximalSplitTorus.1.1 w)) +ᵥ α x

section TowerChart

variable {K : Type u} [Field K] [Algebra k K] [Algebra ℓ K] [IsScalarTower k ℓ K]
  [FiniteDimensional k K] [IsGalois k K] [FiniteDimensional ℓ K] [IsGalois ℓ K]
  [Smooth G.X.hom] [LocallyOfFiniteType G.X.hom]
  (P : GaloisCompatiblePinningData k K G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion) (hjc : IsClosedSubgroup P.inclusion)
  (C : IntegerValuationBuildingData (henselianExtensionValuation hv hH ℓ) (baseChanged k ℓ G))
  (a : C.S.toGrp ⟶ ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus).toGrp)
  (ha : IsLargestSplitSubtorus a)
  (hCa : a ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion = C.i)

private theorem extensionChart :
    HasSplitChart B (quasiSplitFiniteSeparableExtension hv hH P B hj hjc C a ha hCa) := by
  intro s₀ hs₀
  let F := quasiSplitFiniteSeparableExtension hv hH P B hj hjc C a ha hCa
  let L : V B.S →ₗ[ℝ] V C.S :=
    (henselianRamificationIndex hv hH ℓ : ℝ) • (cocharacterMapReal s₀).comp
      (splitCocharacterBaseChange (K := ℓ) B.S B.isMaximalSplitTorus.1.1).toLinearMap
  change ∃ α : B.Apartment → C.Apartment,
    (∀ x, F.embedding (B.apartmentMap x) = C.apartmentMap (α x)) ∧
    ∀ x w, α ((rootAnnihilator B.i).mkQ w +ᵥ x) =
      (rootAnnihilator C.i).mkQ (L w) +ᵥ α x
  let o := B.chevalleyPoint hv hH P hj hjc
  let p := C.chevalleyPoint (henselianExtensionValuation_surjective hv hH ℓ)
    (henselianExtensionValuation_henselian hv hH ℓ) (P.baseChangeTower ℓ)
    (baseChangeTower_represents hv hH P B hj C a ha hCa)
    (baseChangeTower_isClosedSubgroup (ℓ := ℓ) P hjc)
  exact affine_chart_of_origin hv hH B (C := C) F.embedding o p L (fun w =>
    quasiSplitFiniteSeparableExtension_apartmentMap_vadd hv hH P B hj hjc C a ha hCa s₀ hs₀ w)

omit [Smooth G.X.hom] in
private theorem pinned_chart_fixed (x : B.Apartment) (τ : K ≃ₐ[k] K) :
    RootFunctionFamily.galoisAction k K P.torus G τ
        (B.pinnedApartmentExtension hv hH P hj hjc x).val =
      (B.pinnedApartmentExtension hv hH P hj hjc x).val := by
  have hx := Set.mem_range_self (f := B.pinnedApartmentExtension hv hH P hj hjc) x
  rw [B.range_pinnedApartmentExtension hv hH P hj hjc] at hx
  exact hx τ

open private towerIteratedMono exists_iteratedSplitMap transportedOrigin_eq
  from Langlands.Geometry.Building.QuasiSplitFiniteSeparableExtension

include B hj hjc a ha hCa in
private theorem normalized_origin_tower :
    (normalizedSplitChevalleyOrigin (henselianExtensionValuation_surjective hv hH ℓ)
      (henselianExtensionValuation_henselian hv hH ℓ) (P.baseChangeTower ℓ)).val =
    RootFunctionFamily.transportEquiv (torusTowerIso k ℓ K P.torus)
      (Iso.symm (towerBaseChangeIso k ℓ K G)) (normalizedSplitChevalleyOrigin hv hH P).val := by
  let := towerIteratedMono (ℓ := ℓ) P hjc
  have h := transportedOrigin_eq hv hH P B hj hjc C a ha hCa
  have hval := congrArg KPApartmentData.Apartment.val h
  have hspec := Classical.choose_spec (Classical.choose_spec
    (exists_iteratedSplitMap hv hH P B hj hjc C a ha hCa))
  exact (hval.trans hspec.2.2.2.1).symm

end TowerChart

private theorem familyChart : HasSplitChart B (E ℓ) := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  let τ := Classical.choice (nonempty_splittingTower Z ℓ)
  let := τ.field
  let := τ.algebra
  let := τ.algebraTop
  let := τ.tower
  let := τ.finite
  let := τ.galois
  let : FiniteDimensional ℓ τ.K := FiniteDimensional.right k ℓ τ.K
  let : IsGalois ℓ τ.K := IsGalois.tower_top_of_isGalois k ℓ τ.K
  let P := Z.galoisCompatiblePinningData (K := τ.K) B.isMaximalSplitTorus.1.1
    B.isConnectedReductive rootDatumExistence τ.split
  have hrep : (torusCentralizer (torusCentralizerFactor B.i Z.represents ≫ Z.inclusion)).IsRepresentedBy
      Z.inclusion := by
    rw [torusCentralizerFactor_comp]
    exact Z.represents
  let C := Classical.choice (nonempty_splitPartBuildingData (ℓ := ℓ) hv hH Z.inclusion hG
    B.isMaximalSplitTorus.1.1 (torusCentralizerFactor B.i Z.represents) Z.isClosedSubgroup hrep)
  let F := quasiSplitFiniteSeparableExtension hv hH P B Z.represents Z.isClosedSubgroup
    C.building C.splitPart C.isLargest C.comp_eq
  have hF : E ℓ = F := rfl
  rw [hF]
  exact extensionChart hv hH B P Z.represents Z.isClosedSubgroup
    C.building C.splitPart C.isLargest C.comp_eq

private theorem family_splitTorus_factors :
    ∃ s₀ : Sℓ ⟶ (E ℓ).target.S,
      CommGroupScheme.groupHom s₀ ≫ (E ℓ).target.i = (GroupScheme.baseChange b).map B.i := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  have hrep : (torusCentralizer (torusCentralizerFactor B.i Z.represents ≫ Z.inclusion)).IsRepresentedBy
      Z.inclusion := by
    rw [torusCentralizerFactor_comp]
    exact Z.represents
  let C := Classical.choice (nonempty_splitPartBuildingData (ℓ := ℓ) hv hH Z.inclusion hG
    B.isMaximalSplitTorus.1.1 (torusCentralizerFactor B.i Z.represents) Z.isClosedSubgroup hrep)
  obtain ⟨s₀, hs₀, _⟩ := C.isLargest.2 Sℓ
    ((GroupScheme.baseChange b).map (torusCentralizerFactor B.i Z.represents))
      (B.isMaximalSplitTorus.1.1.baseChange b)
  refine ⟨Additive.ofMul s₀, ?_⟩
  change s₀ ≫ C.building.i = (GroupScheme.baseChange b).map B.i
  rw [← C.comp_eq, ← Category.assoc, hs₀, ← Functor.map_comp, torusCentralizerFactor_comp]

end FamilyChart

section BuildingComparison

variable {k : Type u} [Field k]
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))}
  (B : IntegerValuationBuildingData v G) (C : IntegerValuationBuildingData v H)
  (e : B.S ≅ C.S) (f : G ≅ H)
  (hsq : B.i ≫ f.hom = CommGroupScheme.groupHom e.hom ≫ C.i)

private theorem comparison_vadd (x : B.Apartment) (w : V B.S) :
    B.apartmentComparison C e f hsq ((rootAnnihilator B.i).mkQ w +ᵥ x) =
      (rootAnnihilator C.i).mkQ (cocharacterRealCongr e w) +ᵥ
        B.apartmentComparison C e f hsq x := by
  have hl : (B.apartmentComparison C e f hsq).linear = translationSpaceTransportEquiv e f hsq := by
    unfold IntegerValuationBuildingData.apartmentComparison
    rw [KPApartmentData.apartmentTransportAffineEquivOfMem_linear]
  rw [AffineEquiv.map_vadd, hl, Submodule.mkQ_apply, translationSpaceTransportEquiv_mk]
  rfl

private theorem eq_buildingComparison
    (F : B.ReducedBuilding → C.ReducedBuilding)
    (hF : ∀ g x, F (g • x) = rationalPoints.map f.hom g • F x)
    (α : B.Apartment → C.Apartment)
    (hα : ∀ x, F (B.apartmentMap x) = C.apartmentMap (α x))
    (hlin : ∀ (x : B.Apartment) (w : V B.S), α ((rootAnnihilator B.i).mkQ w +ᵥ x) =
      (rootAnnihilator C.i).mkQ (cocharacterRealCongr e w) +ᵥ α x) :
    F = B.buildingComparison C e f hsq := by
  let β := B.apartmentComparison C e f hsq
  have hαN (n : normalizerPoints B.i) (x : B.Apartment) :
      α (n • x) = normalizerPointsTransportEquiv e f hsq n • α x := by
    apply C.apartment.apartmentMap_injective C.isConnectedReductive C.isMaximalSplitTorus
    change C.apartmentMap (α (n • x)) =
      C.apartmentMap (normalizerPointsTransportEquiv e f hsq n • α x)
    rw [← hα, ← B.normalizer_smul_apartmentMap, hF, hα, ← C.normalizer_smul_apartmentMap]
    rfl
  have hβN (n : normalizerPoints B.i) (x : B.Apartment) :
      β (n • x) = normalizerPointsTransportEquiv e f hsq n • β x := by
    unfold β IntegerValuationBuildingData.apartmentComparison
    exact KPApartmentData.apartmentTransportAffineEquivOfMem_smul _ _ _ _ _ _ _ n x
  obtain ⟨o⟩ := (inferInstance : Nonempty B.Apartment)
  let d : TranslationSpace C.i := α o -ᵥ β o
  have hshift (x : B.Apartment) : α x = d +ᵥ β x := by
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (x -ᵥ o)
    have hx : (rootAnnihilator B.i).mkQ w +ᵥ o = x := by
      rw [Submodule.mkQ_apply, hw, vsub_vadd]
    rw [← hx, hlin, show β ((rootAnnihilator B.i).mkQ w +ᵥ o) =
      (rootAnnihilator C.i).mkQ (cocharacterRealCongr e w) +ᵥ β o from
      comparison_vadd B C e f hsq o w, vadd_comm d, vsub_vadd]
  have hd (m : normalizerPoints C.i) : translationAction C.i m d = d := by
    obtain ⟨n, rfl⟩ := (normalizerPointsTransportEquiv e f hsq).surjective m
    have h := hαN n o
    rw [hshift (n • o), hβN, hshift o, KPApartmentData.smul_vadd] at h
    exact (vadd_right_cancel _ h).symm
  obtain ⟨R, _⟩ := relativeRootReflectionExistence k H C.isConnectedReductive C.S C.i
    C.isMaximalSplitTorus
  have hd₀ := eq_zero_of_forall_translationAction_eq R hd
  funext y
  obtain ⟨g, x, rfl⟩ := B.exists_smul_apartmentMap y
  rw [hF, hα, B.buildingComparison_smul, B.buildingComparison_apartmentMap, hshift, hd₀, zero_vadd]

end BuildingComparison

section Identity

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (B : IntegerValuationBuildingData v G)
  (Z : TorusCentralizerTorusData B.i) (hG : IsQuasiSplit G)

private theorem self_normalization (F : FiniteSeparableBuildingExtension B k) :
    F.valuation = v ∧ F.ramificationIndex = 1 := by
  obtain ⟨x, hx⟩ := F.valuation_surjective (WithZero.exp 1)
  have h := F.valuation_base x
  rw [Algebra.algebraMap_self_apply, hx] at h
  have hx₀ : v x ≠ 0 := by
    intro h₀
    rw [h₀, zero_pow F.ramificationIndex_pos.ne'] at h
    exact WithZero.exp_ne_zero h
  have hh := congrArg WithZero.log h
  rw [WithZero.log_exp, WithZero.log_pow] at hh
  have he : F.ramificationIndex = 1 := by
    have hn : (F.ramificationIndex : ℤ) * WithZero.log (v x) = 1 := by
      simpa only [nsmul_eq_mul] using hh.symm
    have hpos : (0 : ℤ) < F.ramificationIndex := by exact_mod_cast F.ramificationIndex_pos
    have hxpos : 1 ≤ WithZero.log (v x) := by
      by_contra! h
      have hnon := mul_nonpos_of_nonneg_of_nonpos hpos.le (show WithZero.log (v x) ≤ 0 by omega)
      omega
    have hle := mul_le_mul_of_nonneg_left hxpos hpos.le
    rw [mul_one, hn] at hle
    omega
  refine ⟨Valuation.ext (fun a => ?_), he⟩
  simpa only [Algebra.algebraMap_self_apply, he, pow_one] using F.valuation_base a

private theorem gm_selfBaseChangeIso :
    (Gm.baseChangeIso (baseMap k k)).hom =
      (selfBaseChangeIso k (Gm (Spec (CommRingCat.of k))).toGrp).hom := by
  apply Grp.hom_ext
  let T := ((GroupScheme.baseChange (baseMap k k)).obj (Gm (Spec (CommRingCat.of k))).toGrp).X
  apply (Gm.pointsEquiv (Spec (CommRingCat.of k)) T).injective
  rw [← Category.id_comp (Gm.baseChangeIso (baseMap k k)).hom.hom.hom,
    Gm.pointsEquiv_baseChangeIso_hom, Gm.baseChangeUnitsEquiv_apply]
  apply Units.ext
  rw [Gm.pointsEquiv_val, Gm.pointsEquiv_val, baseChangePointsEquiv_left,
    Over.id_left, Category.id_comp, selfBaseChangeIso_hom_left]
  rfl

private def identityTorusIso (S : CommGroupScheme (Spec (CommRingCat.of k))) :
    S ≅ (CommGroupScheme.baseChange (baseMap k k)).obj S :=
  CommGroupScheme.isoOfGroupIso (identityScalarChangeIso S.toGrp)

omit [IsAffineHom G.X.hom] in
private theorem identity_square {S : CommGroupScheme (Spec (CommRingCat.of k))}
    (i : S.toGrp ⟶ G) :
    i ≫ (identityScalarChangeIso G).hom =
      CommGroupScheme.groupHom (identityTorusIso S).hom ≫ (GroupScheme.baseChange (baseMap k k)).map i := by
  change i ≫ (selfBaseChangeIso k G).inv =
    (selfBaseChangeIso k S.toGrp).inv ≫ (GroupScheme.baseChange (baseMap k k)).map i
  apply (cancel_mono (selfBaseChangeIso k G).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    selfBaseChangeIso_hom_naturality, Iso.inv_hom_id_assoc]

private theorem identity_cocharacter (S : CommGroupScheme (Spec (CommRingCat.of k)))
    (ν : cocharacterLattice S) :
    cocharacterLattice.baseChange (baseMap k k) S ν = ν ≫ (identityTorusIso S).hom := by
  let U := Gm (Spec (CommRingCat.of k))
  have hu : Gm.baseChangeIso (baseMap k k) = selfBaseChangeIso k U.toGrp :=
    Iso.ext gm_selfBaseChangeIso
  change (Gm.commBaseChangeIso (baseMap k k)).inv ≫
    (CommGroupScheme.baseChange (baseMap k k)).map ν = ν ≫ (identityTorusIso S).hom
  exact congrArg Additive.ofMul (by
    change (Gm.baseChangeIso (baseMap k k)).inv ≫ (GroupScheme.baseChange (baseMap k k)).map ν.toMul =
      ν.toMul ≫ (selfBaseChangeIso k S.toGrp).inv
    rw [hu]
    exact (identity_square ν.toMul).symm)

private theorem identity_direction {S T : CommGroupScheme (Spec (CommRingCat.of k))}
    (hS : IsSplitTorus S.toGrp) (e : (CommGroupScheme.baseChange (algebraBaseMap k k)).obj S ≅ T)
    (w : V S) :
    cocharacterMapReal e.hom (splitCocharacterBaseChange (K := k) S hS w) =
      cocharacterRealCongr (identityTorusIso S ≪≫ e) w := by
  induction w using TensorProduct.inductionOn with
  | tmul r ν =>
    rw [splitCocharacterBaseChange_tmul, cocharacterMapReal_tmul, cocharacterRealCongr_tmul,
      identity_cocharacter, Iso.trans_hom, Category.assoc]
  | add v w hv hw => rw [map_add, map_add, map_add, hv, hw]

private theorem identity_special_of_chart (F : FiniteSeparableBuildingExtension B k)
    (s₀ : (CommGroupScheme.baseChange (algebraBaseMap k k)).obj B.S ⟶ F.target.S)
    (hs₀ : CommGroupScheme.groupHom s₀ ≫ F.target.i =
      (GroupScheme.baseChange (algebraBaseMap k k)).map B.i)
    (α : B.Apartment → F.target.Apartment)
    (hα : ∀ x, F.embedding (B.apartmentMap x) = F.target.apartmentMap (α x))
    (hlin : ∀ (x : B.Apartment) (w : V B.S),
      α ((rootAnnihilator B.i).mkQ w +ᵥ x) =
        (rootAnnihilator F.target.i).mkQ ((F.ramificationIndex : ℝ) •
          cocharacterMapReal s₀ (splitCocharacterBaseChange (K := k) B.S
            B.isMaximalSplitTorus.1.1 w)) +ᵥ α x)
    (x : B.ReducedBuilding) : F.target.IsSpecialPoint (F.embedding x) ↔ B.IsSpecialPoint x := by
  obtain ⟨hv', he⟩ := self_normalization B F
  obtain ⟨v', hsurj, r, hpos, hbase, C, embed, hembed⟩ := F
  change v' = v at hv'
  subst v'
  change r = 1 at he
  subst r
  change CommGroupScheme.groupHom s₀ ≫ C.i = (GroupScheme.baseChange (baseMap k k)).map B.i at hs₀
  have hm := B.isMaximalSplitTorus.baseChange_fieldIso (RingEquiv.refl k)
  let : IsIso (CommGroupScheme.groupHom s₀) :=
    hm.2 C.S C.i C.isMaximalSplitTorus.1 (CommGroupScheme.groupHom s₀) hs₀
  let e₀ := CommGroupScheme.isoOfGroupIso (asIso (CommGroupScheme.groupHom s₀))
  let e := identityTorusIso B.S ≪≫ e₀
  have hs : B.i ≫ (identityScalarChangeIso G).hom = CommGroupScheme.groupHom e.hom ≫ C.i := by
    rw [identity_square B.i]
    change _ = (CommGroupScheme.groupHom (identityTorusIso B.S).hom ≫
      CommGroupScheme.groupHom s₀) ≫ C.i
    rw [Category.assoc]
    rw [hs₀]
  have hequiv (g : rationalPoints G) (y : B.ReducedBuilding) :
      embed (g • y) = rationalPoints.map (identityScalarChangeIso G).hom g • embed y := by
    rw [rationalPoints_map_identityScalarChangeIso]
    exact hembed g y
  have hcompare := eq_buildingComparison B C e (identityScalarChangeIso G) hs embed hequiv α hα
    (fun y w => by
      have h := hlin y w
      change α ((rootAnnihilator B.i).mkQ w +ᵥ y) =
        (rootAnnihilator C.i).mkQ ((↑(1 : ℕ) : ℝ) • cocharacterMapReal e₀.hom
          (splitCocharacterBaseChange (K := k) B.S B.isMaximalSplitTorus.1.1 w)) +ᵥ α y at h
      simpa only [Nat.cast_one, one_smul, identity_direction] using h)
  change C.IsSpecialPoint (embed x) ↔ B.IsSpecialPoint x
  rw [show embed x = B.buildingComparison C e (identityScalarChangeIso G) hs x from congrFun hcompare x]
  exact B.isSpecialPoint_buildingComparison_iff C e (identityScalarChangeIso G) hs x

private theorem family_identity (x : B.ReducedBuilding) :
    ((quasiSplitScalarExtensions hv hH Z hG) k).target.IsSpecialPoint
      (((quasiSplitScalarExtensions hv hH Z hG) k).embedding.toFun x) ↔ B.IsSpecialPoint x := by
  obtain ⟨s₀, hs₀⟩ := family_splitTorus_factors (ℓ := k) hv hH B Z hG
  obtain ⟨α, hα, hlin⟩ := familyChart hv hH B Z hG s₀ hs₀
  exact identity_special_of_chart B _ s₀ hs₀ α hα hlin x

end Identity

section SplitRestriction

variable {k ℓ K : Type u} [Field k] [Field ℓ] [Field K]
  [Algebra k ℓ] [Algebra k K] [Algebra ℓ K] [IsScalarTower k ℓ K]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  (T : CommGroupScheme (Spec (CommRingCat.of k)))

local notation "b" => algebraBaseMap k ℓ
local notation "c" => algebraBaseMap ℓ K
local notation "d" => algebraBaseMap k K
local notation "Tℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "TK" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange d) T
local notation "Gℓ" => baseChanged k ℓ G
local notation "GK" => baseChanged k K G

omit [Algebra ℓ K] [IsScalarTower k ℓ K] in
private theorem fixed_restriction_of_eval
    (φ : RootFunctionFamily TK GK) (ψ : RootFunctionFamily Tℓ Gℓ)
    (M : characterLattice Tℓ → characterLattice TK) (R : rationalPoints Gℓ → rationalPoints GK)
    (σ : ℓ ≃ₐ[k] ℓ) (τ : K ≃ₐ[k] K)
    (hψ : ∀ a g, ψ a g = φ (M a) (R g))
    (hM : ∀ a, M (characterLattice.galoisRepresentation k ℓ T σ a) =
      characterLattice.galoisRepresentation k K T τ (M a))
    (hR : ∀ g, R (rationalConjugate k ℓ G σ g) = rationalConjugate k K G τ (R g))
    (hφ : RootFunctionFamily.galoisAction k K T G τ φ = φ) :
    RootFunctionFamily.galoisAction k ℓ T G σ ψ = ψ := by
  apply RootFunctionFamily.ext
  intro a' g'
  obtain ⟨a, rfl⟩ := (Representation.apply_bijective
    (characterLattice.galoisRepresentation k ℓ T) σ).2 a'
  obtain ⟨g, rfl⟩ := (rationalConjugate k ℓ G σ).surjective g'
  rw [RootFunctionFamily.galoisAction_apply_conjugate, hψ, hψ, hM, hR]
  have he := RootFunctionFamily.galoisAction_apply_conjugate k K T G τ φ (M a) (R g)
  rw [hφ] at he
  exact he.symm

private def towerCharacterMap (a : characterLattice Tℓ) : characterLattice TK :=
  (characterLattice.congr (torusTowerIso k ℓ K T)).symm (characterLattice.baseChange c Tℓ a)

private def towerPointMap (g : rationalPoints Gℓ) : rationalPoints GK :=
  rationalPoints.map (Iso.symm (towerBaseChangeIso k ℓ K G)).inv (rationalExtend ℓ K Gℓ g)

private def towerRestriction (φ : RootFunctionFamily TK GK) : RootFunctionFamily Tℓ Gℓ :=
  ⟨fun a g => φ (towerCharacterMap T a) (towerPointMap g)⟩

private theorem fieldRestrict_eq_towerRestriction (φ : RootFunctionFamily TK GK) :
    RootFunctionFamily.fieldRestrict (k := ℓ) (K := K) (S := Tℓ) (G := Gℓ)
      (RootFunctionFamily.transportEquiv (torusTowerIso k ℓ K T)
        (Iso.symm (towerBaseChangeIso k ℓ K G)) φ) = towerRestriction T φ := by
  apply RootFunctionFamily.ext
  intro a g
  simp only [RootFunctionFamily.fieldRestrict_apply, RootFunctionFamily.transportEquiv_apply,
    towerRestriction, RootFunctionFamily.coe_mk, towerCharacterMap, towerPointMap]

private theorem towerPointMap_galois (σ : ℓ ≃ₐ[k] ℓ) (τ : K ≃ₐ[k] K)
    (hcommutes : ∀ a : ℓ, algebraMap ℓ K (σ a) = τ (algebraMap ℓ K a)) (g : rationalPoints Gℓ) :
    towerPointMap (rationalConjugate k ℓ G σ g) = rationalConjugate k K G τ (towerPointMap g) := by
  unfold towerPointMap
  rw [Iso.symm_inv, towerBaseChangeIso_map_extend, towerBaseChangeIso_map_extend]
  exact relativeRationalExtend_conjugate_of_commutes k ℓ K G σ τ hcommutes g

private theorem towerCharacterMap_galois (σ : ℓ ≃ₐ[k] ℓ) (τ : K ≃ₐ[k] K)
    (hcommutes : ∀ a : ℓ, algebraMap ℓ K (σ a) = τ (algebraMap ℓ K a)) (a : characterLattice Tℓ) :
    towerCharacterMap T (characterLattice.galoisRepresentation k ℓ T σ a) =
      characterLattice.galoisRepresentation k K T τ (towerCharacterMap T a) := by
  have hcomm : c ≫ galoisBaseMap k ℓ σ = galoisBaseMap k K τ ≫ c := by
    change Spec.map (CommRingCat.ofHom (algebraMap ℓ K)) ≫
      Spec.map (CommRingCat.ofHom σ.toRingHom) =
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℓ K))
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun f : ℓ →+* K => Spec.map (CommRingCat.ofHom f)) (RingHom.ext hcommutes)
  unfold towerCharacterMap
  rw [characterLattice.congr_symm_apply, characterLattice.congr_symm_apply]
  exact StarActionFiniteStage.towerCharacterOf_transport b c T d (algebraBaseMap_comp_algebraBaseMap k ℓ K)
    (galoisBaseMap k ℓ σ) (galoisBaseMap_over k ℓ σ)
    (galoisBaseMap k K τ) (galoisBaseMap_over k K τ) hcomm a

private theorem galois_fixed_restrict [Normal k ℓ] [Normal k K]
    (φ : RootFunctionFamily TK GK)
    (hφ : ∀ τ : K ≃ₐ[k] K, RootFunctionFamily.galoisAction k K T G τ φ = φ)
    (σ : ℓ ≃ₐ[k] ℓ) :
    RootFunctionFamily.galoisAction k ℓ T G σ (towerRestriction T φ) = towerRestriction T φ := by
  obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective (F := k) (K₁ := ℓ) K σ
  change τ.restrictNormal ℓ = σ at hτ
  have hcommutes (x : ℓ) : algebraMap ℓ K (σ x) = τ (algebraMap ℓ K x) := by
    rw [← hτ]
    exact AlgEquiv.restrictNormal_commutes τ ℓ x
  exact fixed_restriction_of_eval T φ (towerRestriction T φ) (towerCharacterMap T)
    (towerPointMap (k := k) (ℓ := ℓ) (K := K) (G := G)) σ τ (fun _ _ => rfl)
    (towerCharacterMap_galois T σ τ hcommutes)
    (towerPointMap_galois σ τ hcommutes) (hφ τ)

omit [Algebra k K] [Algebra ℓ K] [IsScalarTower k ℓ K] in
private theorem galois_fixed_transport {T' : CommGroupScheme (Spec (CommRingCat.of k))}
    (e : T ≅ T') (ψ : RootFunctionFamily Tℓ Gℓ) (σ : ℓ ≃ₐ[k] ℓ)
    (hψ : RootFunctionFamily.galoisAction k ℓ T G σ ψ = ψ) :
    RootFunctionFamily.galoisAction k ℓ T' G σ
      (RootFunctionFamily.transportEquiv ((CommGroupScheme.baseChange b).mapIso e) (Iso.refl Gℓ) ψ) =
    RootFunctionFamily.transportEquiv ((CommGroupScheme.baseChange b).mapIso e) (Iso.refl Gℓ) ψ := by
  have hcomm (a : characterLattice ((CommGroupScheme.baseChange b).obj T')) :=
    characterLattice.galoisRepresentation_naturality k ℓ e.hom σ⁻¹ a
  apply RootFunctionFamily.ext
  intro a g
  simp only [RootFunctionFamily.galoisAction_apply, RootFunctionFamily.transportEquiv_apply,
    characterLattice.congr_symm_apply, Functor.mapIso_hom, Iso.refl_inv,
    rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id, ← hcomm]
  exact congrArg (fun (φ : RootFunctionFamily Tℓ Gℓ) =>
    φ ((CommGroupScheme.baseChange b).map e.hom ≫ a) g) hψ

end SplitRestriction

section TorusRestriction

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [Smooth G.X.hom]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))} {j : T.toGrp ⟶ G} [Mono j.hom.hom.left]
  (e : S ≅ T)

private theorem restrictTorusIso
    (hS : IsSplitTorus S.toGrp) (hT : IsSplitTorus T.toGrp)
    (hpairs : RelativeRoot.HasOppositeFactorPairs j)
    {φ : RootFunctionFamily T G} (hφ : IsRootDatumValuation j φ)
    (hroot : ∀ a ∈ relativeRoots j, ∀ n : ℕ, n • a ∈ relativeRoots j → n = 1) :
    torusRestrictedRootFunctionFamily hS hT hpairs hφ e.hom =
      RootFunctionFamily.transportEquiv e.symm (Iso.refl G) φ := by
  let eG : S.toGrp ≅ T.toGrp :=
    ⟨CommGroupScheme.groupHom e.hom, CommGroupScheme.groupHom e.inv,
      congrArg Additive.toMul e.hom_inv_id, congrArg Additive.toMul e.inv_hom_id⟩
  let : IsIso (CommGroupScheme.groupHom e.hom) := eG.isIso_hom
  let : Mono (CommGroupScheme.groupHom e.hom).hom.hom.left := inferInstance
  let : Mono (CommGroupScheme.groupHom e.hom ≫ j).hom.hom.left := by
    change Mono ((CommGroupScheme.groupHom e.hom).hom.hom.left ≫ j.hom.hom.left)
    infer_instance
  have hsq : j ≫ (Iso.refl G).hom =
      CommGroupScheme.groupHom e.symm.hom ≫ (CommGroupScheme.groupHom e.hom ≫ j) := by
    change j ≫ 𝟙 G = Additive.toMul e.inv ≫ (Additive.toMul e.hom ≫ j)
    rw [← Category.assoc, ← show Additive.toMul (e.inv ≫ e.hom) =
      Additive.toMul e.inv ≫ Additive.toMul e.hom from rfl, Iso.inv_hom_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  let ψ := RootFunctionFamily.transportEquiv e.symm (Iso.refl G) φ
  have hψ := hφ.transport e.symm (Iso.refl G) hsq
  symm
  refine torusRestrictedRootFunctionFamily_unique hS hT hpairs hφ e.hom ψ
    hψ.eq_top_of_not_mem_roots hψ.eq_top_of_not_mem ?_
  intro a ha r
  let a' := characterLattice.congr e a
  have heq : characterLattice.congr e.symm a' = a := by
    change e.hom ≫ e.inv ≫ a = a
    rw [Iso.hom_inv_id_assoc]
  have ha' : a' ∈ relativeRoots j :=
    (roots_mem_of_transport_iff e.symm (Iso.refl G) hsq a').mp (by rwa [heq])
  have hfil : rootFiltration (CommGroupScheme.groupHom e.hom ≫ j) ψ a r =
      (hφ.filtrationSubgroup a' r : Set (rationalPoints G)) := by
    ext g
    rw [← heq]
    change g ∈ rootFiltration (CommGroupScheme.groupHom e.hom ≫ j)
        (RootFunctionFamily.transportEquiv e.symm (Iso.refl G) φ) (characterLattice.congr e.symm a') r ↔
      g ∈ rootFiltration j φ a' r
    simpa only [Iso.refl_hom, rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id] using
      rootFiltration_transport_iff e.symm (Iso.refl G) hsq φ a' r g
  rw [hfil]
  congr 1
  unfold torusRestrictedRootDepthSubgroup
  refine le_antisymm ?_ (iSup_le fun χ => iSup_le fun hχ => iSup_le fun n =>
    iSup_le fun _ => iSup_le fun hn => ?_)
  · have hh : e.hom ≫ a' = 1 • a := by
      rw [one_nsmul]
      exact heq
    refine le_iSup_of_le a' (le_iSup_of_le ha' ?_)
    refine le_iSup_of_le (1 : ℕ) (le_iSup_of_le Nat.one_pos (le_iSup_of_le hh ?_))
    simp
  · have hχ' : χ = n • a' := by
      have h := congrArg (characterLattice.congr e).toAddMonoidHom hn
      rw [map_nsmul] at h
      change e.inv ≫ e.hom ≫ χ = n • a' at h
      rwa [Iso.inv_hom_id_assoc] at h
    have hn' := hroot a' ha' n (hχ' ▸ hχ)
    subst n
    simp [hχ']

private theorem rootMultiplier_of_reduced
    {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    (P : RootPairing J ℤ X Y) [P.IsReduced] {a a' : J} {n : ℕ}
    (hn : P.root a' = n • P.root a) : n = 1 := by
  have hdep : ¬ LinearIndependent ℤ ![P.root a', P.root a] := by
    intro hind
    have h := (LinearIndependent.pair_iff.mp hind) (1 : ℤ) (-(n : ℤ)) (by
      rw [hn, one_smul, neg_smul, Nat.cast_smul_eq_nsmul, add_neg_cancel])
    exact one_ne_zero h.1
  have heval (a : J) : P.coroot' a (P.root a) = 2 := by rw [RootPairing.root_coroot'_eq_pairing,
    RootPairing.pairing_same]
  rcases RootPairing.IsReduced.eq_or_eq_neg (P := P) a' a hdep with h | h <;>
    have hh := congrArg (P.coroot' a) (hn.symm.trans h) <;>
    simp only [map_nsmul, map_neg, heval, nsmul_eq_mul] at hh <;> omega

end TorusRestriction

section SplitOrigin

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {S T : CommGroupScheme (Spec (CommRingCat.of k))}

private theorem restrictField_transport_torus (e : S ≅ T)
    (φ : RootFunctionFamily ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
      (baseChanged k K G)) :
    RootFunctionFamily.transportEquiv e (Iso.refl G)
      (RootFunctionFamily.fieldRestrict (k := k)
        (RootFunctionFamily.transportEquiv
          ((CommGroupScheme.baseChange (algebraBaseMap k K)).mapIso e).symm
          (Iso.refl (baseChanged k K G)) φ)) = RootFunctionFamily.fieldRestrict (k := k) φ := by
  apply RootFunctionFamily.ext
  intro χ g
  simp only [RootFunctionFamily.transportEquiv_apply, RootFunctionFamily.fieldRestrict_apply,
    characterLattice.congr_symm_apply, Iso.symm_hom, Functor.mapIso_inv, Iso.refl_inv,
    rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id, characterLattice.baseChange_precomp]
  rw [← Category.assoc, ← Functor.map_comp, e.inv_hom_id,
    (CommGroupScheme.baseChange (algebraBaseMap k K)).map_id, Category.id_comp]

variable [IsGalois k K] [FiniteDimensional k K] [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (P : GaloisCompatiblePinningData k K G)
  (B : IntegerValuationBuildingData v G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion) (hjc : IsClosedSubgroup P.inclusion)

open private splitOppositePairs from Langlands.Geometry.Building.QuasiSplitChevalleyApartment

set_option maxHeartbeats 680000 in
private theorem split_origin_restrict (e : B.S ≅ P.torus)
    (he : CommGroupScheme.groupHom e.hom = torusCentralizerFactor B.i hj) :
    RootFunctionFamily.transportEquiv e (Iso.refl G) (B.chevalleyPoint hv hH P hj hjc).val =
      RootFunctionFamily.fieldRestrict (k := k) (K := K) (S := P.torus) (G := G)
        (henselianSplitChevalleyOrigin hv hH P).val := by
  let jK := (GroupScheme.baseChange (algebraBaseMap k K)).map P.inclusion
  let hmax := P.isMaximalTorus_baseChange.isMaximalSplitTorus P.isSplitTorus_baseChange
  let : Mono jK.hom.hom.left := mono_of_isMaximalSplitTorus hmax
  have hpairs := splitOppositePairs P
  let d := torusTransportRootDatum P.torusIso P.pinning.rootDatum
  have hd := ChevalleyOrigin.isRootDatumOf_transport P
  let : P.pinning.rootDatum.IsReduced := P.pinning.isReduced
  let : d.IsReduced := torusTransportRootDatum_isReduced P.torusIso P.pinning.rootDatum
  let TK := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj P.torus
  have hroots : Set.range d.root = relativeRoots (T := TK) jK := hd.2.1
  have hroot (a : characterLattice TK) (ha : a ∈ relativeRoots (T := TK) jK) (n : ℕ)
      (hn : n • a ∈ relativeRoots (T := TK) jK) : n = 1 := by
    rw [← hroots] at ha hn
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨i', hi⟩ := hn
    exact rootMultiplier_of_reduced d (a := i) (a' := i') hi
  let eK := (CommGroupScheme.baseChange (algebraBaseMap k K)).mapIso e
  let o := henselianSplitChevalleyOrigin hv hH P
  let s : B.S ⟶ P.torus := Additive.ofMul (torusCentralizerFactor B.i hj)
  let t := (CommGroupScheme.baseChange (algebraBaseMap k K)).map s
  let SK := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj B.S
  have hS : IsSplitTorus SK.toGrp := B.isMaximalSplitTorus.1.1.baseChange (algebraBaseMap k K)
  let R := torusRestrictedRootFunctionFamily (S := SK) (T := TK) (i := jK)
    hS P.isSplitTorus_baseChange hpairs o.isValuation
  have hs : t = eK.hom :=
    congrArg (CommGroupScheme.baseChange (algebraBaseMap k K)).map (congrArg Additive.ofMul he.symm)
  have hval : (B.chevalleyPoint hv hH P hj hjc).val =
      RootFunctionFamily.fieldRestrict (k := k) (K := K) (S := B.S) (G := G) (R t) :=
    B.chevalleyPoint_val hv hH P hj hjc
  have hR : R t = RootFunctionFamily.transportEquiv eK.symm (Iso.refl (baseChanged k K G)) o.val :=
    (congrArg R hs).trans (restrictTorusIso eK hS P.isSplitTorus_baseChange hpairs o.isValuation hroot)
  rw [hval, hR]
  exact restrictField_transport_torus e o.val

end SplitOrigin

private def HasSplitGaloisComparison {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
    [FiniteDimensional k ℓ] [IsGalois k ℓ]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {v : Valuation k (WithZero (Multiplicative ℤ))} (B : IntegerValuationBuildingData v G)
    (F : FiniteSeparableBuildingExtension B ℓ) : Prop :=
  ∀ (T : CommGroupScheme (Spec (CommRingCat.of k))) (t : T.toGrp ⟶ G) (s : B.S ⟶ T),
    CommGroupScheme.groupHom s ≫ t = B.i → IsMaximalTorus t →
    ∀ (hT : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T)
          ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map t)),
      haveI : Mono ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map t).hom.hom.left :=
        mono_of_isMaximalSplitTorus hT
      ∀ (D : KPApartmentData (S := (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T)
          ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map t) (IntegerValuation.order F.valuation))
        (C : CentralizerDatum (S := (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T)
          ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map t))
        (hω : IntegerValuation.IsOmegaCompatible F.valuation D C)
        (eS : F.target.S ≅ (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T)
        (h : F.target.i ≫ (Iso.refl (baseChanged k ℓ G)).hom =
          CommGroupScheme.groupHom eS.hom ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map t),
        let Bℓ : IntegerValuationBuildingData F.valuation (baseChanged k ℓ G) :=
          ⟨F.target.isConnectedReductive, _, _, hT, D, C, hω⟩
        ∀ θ : B.ReducedBuilding → D.ReducedBuilding,
          IsGaloisScalarExtension ℓ F.valuation t B s D F.ramificationIndex θ ↔
            θ = F.target.buildingComparison Bℓ eS (Iso.refl (baseChanged k ℓ G)) h ∘ F.embedding

section GaloisComparison

variable {k ℓ K : Type u} [Field k] [Field ℓ] [Field K]
  [Algebra k ℓ] [Algebra k K] [Algebra ℓ K] [IsScalarTower k ℓ K]
  [FiniteDimensional k ℓ] [IsGalois k ℓ] [FiniteDimensional k K] [IsGalois k K]
  [FiniteDimensional ℓ K] [IsGalois ℓ K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (B : IntegerValuationBuildingData v G)
  (P : GaloisCompatiblePinningData k K G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion) (hjc : IsClosedSubgroup P.inclusion)
  (C : IntegerValuationBuildingData (henselianExtensionValuation hv hH ℓ) (baseChanged k ℓ G))
  (a : C.S.toGrp ⟶
    ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus).toGrp)
  (ha : IsLargestSplitSubtorus a)
  (hCa : a ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion = C.i)

local notation "b" => algebraBaseMap k ℓ
local notation "Gℓ" => baseChanged k ℓ G
local notation "Q" => P.baseChangeTower ℓ
local notation "hvℓ" => henselianExtensionValuation_surjective hv hH ℓ
local notation "hHℓ" => henselianExtensionValuation_henselian hv hH ℓ
local notation "hjℓ" => baseChangeTower_represents hv hH P B hj C a ha hCa
local notation "hjcℓ" => baseChangeTower_isClosedSubgroup (ℓ := ℓ) P hjc
local notation "p" => C.chevalleyPoint hvℓ hHℓ Q hjℓ hjcℓ
local notation "o" => B.chevalleyPoint hv hH P hj hjc
local notation "F" => quasiSplitFiniteSeparableExtension hv hH P B hj hjc C a ha hCa

private theorem split_target_origin_fixed (e : C.S ≅ (Q).torus)
    (he : CommGroupScheme.groupHom e.hom = a) (σ : ℓ ≃ₐ[k] ℓ) :
    RootFunctionFamily.galoisAction k ℓ P.torus G σ
        (RootFunctionFamily.transportEquiv e (Iso.refl Gℓ) (p).val) =
      RootFunctionFamily.transportEquiv e (Iso.refl Gℓ) (p).val := by
  let : Smooth (Gℓ).X.hom := C.isConnectedReductive.smooth
  have he' : CommGroupScheme.groupHom e.hom = torusCentralizerFactor C.i hjℓ := by
    apply (hjℓ).hom_ext
    rw [he, torusCentralizerFactor_comp]
    exact hCa
  let ψ := RootFunctionFamily.transportEquiv e (Iso.refl Gℓ) (p).val
  let c : ℝ := henselianRamificationIndex hvℓ hHℓ K
  have hc : 0 < c := Nat.cast_pos.mpr (henselianRamificationIndex_spec hvℓ hHℓ K).1
  let φ := (normalizedSplitChevalleyOrigin hv hH P).val
  have hφ (τ : K ≃ₐ[k] K) : RootFunctionFamily.galoisAction k K P.torus G τ φ = φ := by
    have h := pinned_chart_fixed hv hH B P hj hjc o τ
    rw [B.pinnedApartmentExtension_chevalleyPoint hv hH P hj hjc] at h
    exact h
  have hres : ψ.rescale c = towerRestriction P.torus φ := by
    have hscale : (normalizedSplitChevalleyOrigin hvℓ hHℓ Q).val =
        (henselianSplitChevalleyOrigin hvℓ hHℓ Q).val.rescale c :=
      RootFunctionFamily.ext (normalizedSplitChevalleyOrigin_scale hvℓ hHℓ Q)
    calc
      ψ.rescale c =
          (RootFunctionFamily.fieldRestrict (k := ℓ)
            (henselianSplitChevalleyOrigin hvℓ hHℓ Q).val).rescale c :=
        congrArg (RootFunctionFamily.rescale c) (split_origin_restrict hvℓ hHℓ Q C hjℓ hjcℓ e he')
      _ = RootFunctionFamily.fieldRestrict (k := ℓ)
            ((henselianSplitChevalleyOrigin hvℓ hHℓ Q).val.rescale c) := rfl
      _ = RootFunctionFamily.fieldRestrict (k := ℓ)
            (normalizedSplitChevalleyOrigin hvℓ hHℓ Q).val := congrArg _ hscale.symm
      _ = RootFunctionFamily.fieldRestrict (k := ℓ)
          (RootFunctionFamily.transportEquiv (torusTowerIso k ℓ K P.torus)
            (Iso.symm (towerBaseChangeIso k ℓ K G)) φ) :=
        congrArg (RootFunctionFamily.fieldRestrict (k := ℓ))
          (normalized_origin_tower hv hH B P hj hjc C a ha hCa)
      _ = towerRestriction P.torus φ := fieldRestrict_eq_towerRestriction P.torus φ
  change RootFunctionFamily.galoisAction k ℓ P.torus G σ ψ = ψ
  apply RootFunctionFamily.rescale_injective hc
  rw [RootFunctionFamily.rescale_galoisAction, hres]
  exact galois_fixed_restrict P.torus φ hφ σ

variable {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (t : T.toGrp ⟶ G) (s : B.S ⟶ T)

local notation "Tℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "tℓ" => CategoryTheory.Functor.map (GroupScheme.baseChange b) t
local notation "vℓ" => henselianExtensionValuation hv hH ℓ
local notation "eRam" => henselianRamificationIndex hv hH ℓ

omit [Smooth G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem comparison_direction
    (eS : C.S ≅ Tℓ) (w : V B.S) :
    cocharacterRealCongr eS (cocharacterMapReal ((CommGroupScheme.baseChange b).map s ≫ eS.inv)
      (splitCocharacterBaseChange (K := ℓ) B.S B.isMaximalSplitTorus.1.1 w)) =
    scalarExtensionDirection ℓ s w := by
  induction w using TensorProduct.inductionOn with
  | tmul r ν =>
    simp only [splitCocharacterBaseChange_tmul, cocharacterMapReal_tmul, cocharacterRealCongr_tmul,
      scalarExtensionDirection, LinearMap.comp_apply, LinearMap.baseChange_tmul]
    change r ⊗ₜ[ℤ] (cocharacterLattice.baseChange b B.S ν ≫
        (((CommGroupScheme.baseChange b).map s ≫ eS.inv) ≫ eS.hom)) =
      r ⊗ₜ[ℤ] cocharacterLattice.baseChange b T (ν ≫ s)
    rw [Category.assoc ((CommGroupScheme.baseChange b).map s), eS.inv_hom_id, Category.comp_id,
      cocharacterLattice.baseChange_comp]
  | add v w hv hw => rw [map_add, map_add, map_add, map_add, hv, hw]

variable [instMono : Mono ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map t).hom.hom.left]

open private galoisScalarExtension_aux from Langlands.Geometry.Building.Admissible.ScalarExtensionProof

omit [Smooth G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem unique_at_normalized_valuation (hG : IsQuasiSplit G)
    (hs : CommGroupScheme.groupHom s ≫ t = B.i) (ht : IsMaximalTorus t)
    (hU : IsMaximalSplitTorus (T := Tℓ) tℓ)
    (D : KPApartmentData (S := Tℓ) tℓ (IntegerValuation.order vℓ)) :
    ∃! θ : B.ReducedBuilding → D.ReducedBuilding,
      IsGaloisScalarExtension ℓ vℓ t B s D eRam θ := by
  have hω (σ : ℓ ≃ₐ[k] ℓ) (x : ℓˣ) :
      IntegerValuation.order vℓ (Units.map σ.toMonoidHom x) = IntegerValuation.order vℓ x := by
    let y := Units.map σ.toMonoidHom x
    have hx := henselianExtensionValuation_log hv hH ℓ x.ne_zero
    have hy := henselianExtensionValuation_log hv hH ℓ y.ne_zero
    have hcoe : (y : ℓ) = σ x := rfl
    rw [hcoe, Langlands.FieldTheory.henselianSeparableAddValuation_invariant] at hy
    change IntegerValuation.order vℓ y = IntegerValuation.order vℓ x
    apply WithTop.coe_injective
    simpa only [IntegerValuation.order, IntegerValuation.orderUnits_toAdd, hcoe] using hy.trans hx.symm
  obtain ⟨x, hx⟩ := hv (WithZero.exp (-1 : ℤ))
  have hx₀ : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact WithZero.zero_ne_coe hx
  have hπ : ∃ π : kˣ, IntegerValuation.order v π = 1 := by
    refine ⟨Units.mk0 x hx₀, ?_⟩
    simp only [IntegerValuation.order, IntegerValuation.orderUnits_toAdd, Units.val_mk0, hx,
      WithZero.log_exp, neg_neg, Int.cast_one]
  exact (galoisScalarExtension_aux B s ℓ hs ht vℓ eRam
    (henselianExtensionValuation_algebraMap hv hH ℓ) hω hG hπ hU D).1

include hj hjc a ha hCa in
private theorem galois_member_comparison (hG : IsQuasiSplit G)
    (hs : CommGroupScheme.groupHom s ≫ t = B.i)
    (hU : IsMaximalSplitTorus (T := Tℓ) tℓ)
    (D : KPApartmentData (S := Tℓ) tℓ (IntegerValuation.order vℓ))
    (hT : IsMaximalTorus t)
    (Zℓ : CentralizerDatum (S := Tℓ) tℓ) (hω : IntegerValuation.IsOmegaCompatible vℓ D Zℓ)
    (eS : C.S ≅ Tℓ)
    (h : C.i ≫ (Iso.refl Gℓ).hom = CommGroupScheme.groupHom eS.hom ≫ tℓ)
    (θ : B.ReducedBuilding → D.ReducedBuilding) :
    let Bℓ : IntegerValuationBuildingData vℓ Gℓ :=
      ⟨C.isConnectedReductive, _, _, hU, D, Zℓ, hω⟩
    IsGaloisScalarExtension ℓ vℓ t B s D eRam θ ↔
      θ = C.buildingComparison Bℓ eS (Iso.refl Gℓ) h ∘ (F).embedding := by
  let Bℓ : IntegerValuationBuildingData vℓ Gℓ :=
    ⟨C.isConnectedReductive, _, _, hU, D, Zℓ, hω⟩
  let f := Iso.refl Gℓ
  let ξ : B.ReducedBuilding → D.ReducedBuilding :=
    C.buildingComparison Bℓ eS f h ∘ (F).embedding
  have hP : IsTorus P.torus.toGrp :=
    IsTorus.of_baseChange (K := K) (T := P.torus.toGrp) P.isSplitTorus_baseChange.isTorus
  have htc := hT.isRepresentedBy_torusCentralizer_of_isTorus
    (CommGroupScheme.groupHom s) hs P.inclusion hj hjc hP
  let ρ := CommGroupScheme.isoOfGroupIso (hj.isoOfIsRepresentedBy htc)
  let ρℓ := (CommGroupScheme.baseChange b).mapIso ρ
  have hρℓ : CommGroupScheme.groupHom ρℓ.hom ≫ tℓ = (GroupScheme.baseChange b).map P.inclusion := by
    change (GroupScheme.baseChange b).map (hj.isoOfIsRepresentedBy htc).hom ≫ tℓ = _
    rw [← Functor.map_comp, hj.isoOfIsRepresentedBy_hom_comp htc]
  let e₀ := eS ≪≫ ρℓ.symm
  have he₀ : e₀ ≪≫ ρℓ = eS := by simp [e₀]
  have hea : CommGroupScheme.groupHom e₀.hom = a := by
    apply (hjℓ).hom_ext
    change CommGroupScheme.groupHom e₀.hom ≫ (GroupScheme.baseChange b).map P.inclusion =
      a ≫ (GroupScheme.baseChange b).map P.inclusion
    rw [hCa, ← hρℓ, ← Category.assoc]
    change CommGroupScheme.groupHom (e₀.hom ≫ ρℓ.hom) ≫ tℓ = C.i
    rw [← Iso.trans_hom, he₀]
    simpa only [Iso.refl_hom, Category.comp_id] using h.symm
  let q : D.Apartment := C.apartmentComparison Bℓ eS f h p
  have hqfix (σ : ℓ ≃ₐ[k] ℓ) :
      RootFunctionFamily.galoisAction k ℓ T G σ q.val = q.val := by
    have hq : RootFunctionFamily.transportEquiv ρℓ f
        (RootFunctionFamily.transportEquiv e₀ f (p).val) = q.val := by
      rw [RootFunctionFamily.transportEquiv_trans, he₀, show f ≪≫ f = f by simp [f]]
      rfl
    rw [← hq]
    exact galois_fixed_transport P.torus ρ _ σ
      (split_target_origin_fixed hv hH B P hj hjc C a ha hCa e₀ hea σ)
  let chart := B.splitApartmentExtension t s hs hU.1.1 D o q (eRam : ℝ)
  let s₀ : (CommGroupScheme.baseChange b).obj B.S ⟶ C.S :=
    (CommGroupScheme.baseChange b).map s ≫ eS.inv
  have hs₀ : CommGroupScheme.groupHom s₀ ≫ C.i = (GroupScheme.baseChange b).map B.i := by
    have h₀ : C.i = CommGroupScheme.groupHom eS.hom ≫ tℓ := by simpa only [Iso.refl_hom, Category.comp_id] using h
    rw [h₀]
    change CommGroupScheme.groupHom ((CommGroupScheme.baseChange b).map s ≫ eS.inv) ≫
      CommGroupScheme.groupHom eS.hom ≫ tℓ = _
    rw [← Category.assoc, ← show CommGroupScheme.groupHom (s₀ ≫ eS.hom) =
      CommGroupScheme.groupHom s₀ ≫ CommGroupScheme.groupHom eS.hom from rfl]
    dsimp only [s₀]
    rw [Category.assoc ((CommGroupScheme.baseChange b).map s), eS.inv_hom_id, Category.comp_id]
    change (GroupScheme.baseChange b).map (CommGroupScheme.groupHom s) ≫ tℓ = _
    rw [← Functor.map_comp, hs]
  have hξ (g : rationalPoints G) (x : B.ReducedBuilding) :
      ξ (g • x) = rationalExtend k ℓ G g • ξ x := by
    change C.buildingComparison Bℓ eS f h ((F).embedding (g • x)) = _
    rw [(F).equivariant, C.buildingComparison_smul]
    simp only [f, ξ, Function.comp_apply, Iso.refl_hom, rationalPoints.map_apply,
      Grp.id_hom_hom, Category.comp_id]
  have hξchart (x : B.Apartment) : ξ (B.apartmentMap x) = D.apartmentMap (chart x) := by
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (x -ᵥ o)
    have hx : (rootAnnihilator B.i).mkQ w +ᵥ o = x := by rw [Submodule.mkQ_apply, hw, vsub_vadd]
    rw [← hx]
    have hap := quasiSplitFiniteSeparableExtension_apartmentMap_vadd hv hH P B hj hjc
      C a ha hCa s₀ hs₀ w
    change C.buildingComparison Bℓ eS f h ((F).embedding (B.apartmentMap
      ((rootAnnihilator B.i).mkQ w +ᵥ o))) = _
    rw [hap, C.buildingComparison_apartmentMap, comparison_vadd, map_smul,
      comparison_direction hv hH B C s]
    dsimp only [chart]
    rw [B.splitApartmentExtension_mk_vadd, B.splitApartmentExtension_origin]
  have hξext : IsGaloisScalarExtension ℓ vℓ t B s D eRam ξ :=
    ⟨hs, hξ, ⟨chart, hξchart, B.splitApartmentExtension_mk_vadd t s hs hU.1.1 D o q _,
      B.splitApartmentExtension_galoisFixed t s hs hU.1.1 D o q _ hqfix⟩⟩
  change IsGaloisScalarExtension ℓ vℓ t B s D eRam θ ↔ θ = ξ
  obtain ⟨_, _, huniq⟩ := unique_at_normalized_valuation hv hH B t s hG hs hT hU D
  exact ⟨fun hθ => (huniq θ hθ).trans (huniq ξ hξext).symm, fun hθ => hθ.symm ▸ hξext⟩

private theorem extension_galois_comparison (hG : IsQuasiSplit G) : HasSplitGaloisComparison B (F) := by
  intro T t s hs ht hT
  let : Mono ((GroupScheme.baseChange b).map t).hom.hom.left := mono_of_isMaximalSplitTorus hT
  intro D Zℓ hω eS h _ θ
  exact galois_member_comparison hv hH B P hj hjc C a ha hCa t s hG hs hT D ht Zℓ hω eS h θ

end GaloisComparison

private theorem family_galois {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
    [FiniteDimensional k ℓ] [IsGalois k ℓ]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring) (B : IntegerValuationBuildingData v G)
    (Z : TorusCentralizerTorusData B.i) (hG : IsQuasiSplit G) :
    HasSplitGaloisComparison B (quasiSplitScalarExtensions hv hH Z hG ℓ) := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  let τ := Classical.choice (nonempty_splittingTower Z ℓ)
  let := τ.field
  let := τ.algebra
  let := τ.algebraTop
  let := τ.tower
  let := τ.finite
  let := τ.galois
  let : FiniteDimensional ℓ τ.K := FiniteDimensional.right k ℓ τ.K
  let : IsGalois ℓ τ.K := IsGalois.tower_top_of_isGalois k ℓ τ.K
  let P := Z.galoisCompatiblePinningData (K := τ.K) B.isMaximalSplitTorus.1.1
    B.isConnectedReductive rootDatumExistence τ.split
  have hrep : (torusCentralizer (torusCentralizerFactor B.i Z.represents ≫ Z.inclusion)).IsRepresentedBy
      Z.inclusion := by
    rw [torusCentralizerFactor_comp]
    exact Z.represents
  let C := Classical.choice (nonempty_splitPartBuildingData (ℓ := ℓ) hv hH Z.inclusion hG
    B.isMaximalSplitTorus.1.1 (torusCentralizerFactor B.i Z.represents) Z.isClosedSubgroup hrep)
  let F := quasiSplitFiniteSeparableExtension hv hH P B Z.represents Z.isClosedSubgroup
    C.building C.splitPart C.isLargest C.comp_eq
  have hF : quasiSplitScalarExtensions hv hH Z hG ℓ = F := rfl
  rw [hF]
  exact extension_galois_comparison hv hH B P Z.represents Z.isClosedSubgroup
    C.building C.splitPart C.isLargest C.comp_eq hG

set_option maxHeartbeats 650000 in
/-- The quasi-split extension for `k/k` preserves and reflects specialness. Over a finite
Galois splitting extension, the affine chart with its fixed origin determines the
transported member uniquely. -/
theorem quasiSplitScalarExtensionComparison :
    QuasiSplitScalarExtensionComparisonStatement.{u} := by
  intro k hk G hAff v hv hH hG B Z E
  constructor
  · intro x
    rw [← Function.Embedding.toFun_eq_coe (E k).embedding]
    dsimp (config := { instances := true }) only [E]
    exact @family_identity k hk G hAff v hv hH B Z hG x
  · intro ℓ _ _ _ _
    dsimp (config := { instances := true }) only [E]
    change HasSplitGaloisComparison B (quasiSplitScalarExtensions hv hH Z hG ℓ)
    exact family_galois (ℓ := ℓ) hv hH B Z hG

end Langlands.Geometry.Building
