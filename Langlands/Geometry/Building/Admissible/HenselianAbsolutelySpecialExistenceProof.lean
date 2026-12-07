import Langlands.Geometry.Building.Admissible.AdaptedSplittingField
import Langlands.Geometry.Building.Admissible.HenselianAbsolutelySpecialAdaptedProof
import Langlands.Geometry.Building.Admissible.HenselianAbsolutelySpecialExistenceStatement
import Langlands.Geometry.Building.Admissible.ScalarExtensionProof
import Langlands.Geometry.Building.HenselianExtensionValuation
import Langlands.Geometry.Building.QuasiSplitAbsolutelySpecialProof
import Langlands.Geometry.Building.QuasiSplitAbsolutelySpecialStatement
import Langlands.Geometry.Building.QuasiSplitIntegerApartmentExistenceProof
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Langlands.GroupScheme.Reductive.GaloisPinningBaseChange

/-! # Constructing adapted pairs with an absolutely special source point -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Geometry.Building

open IntegerValuationBuildingData

set_option maxHeartbeats 600000 in
private theorem exists_extensionApartmentData
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G)
    (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) (t : T.toGrp ⟶ G)
    (L : Type u) [Field L] [Algebra (inertiaFixedField F) L]
    [FiniteDimensional (inertiaFixedField F) L]
    (v : Valuation L (WithZero (Multiplicative ℤ))) (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring)
    (hres : IsAlgClosed (IsLocalRing.ResidueField v.valuationSubring))
    (hT : IsMaximalSplitTorus
      (T := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).map t))
    [Mono ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).map t).hom.hom.left] :
    ∃ (_ : IsConnectedReductive (baseChanged (inertiaFixedField F) L G))
      (D : KPApartmentData
        (S := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).obj T)
        ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).map t)
        (IntegerValuation.order v))
      (C : CentralizerDatum
        (S := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).obj T)
        ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).map t)),
      IntegerValuation.IsOmegaCompatible v D C := by
  have hGℓ := connectedReductiveFieldExtensionStatement (inertiaFixedField F) L G hG
  have hqs := Langlands.GroupScheme.henselianDiscreteQuasiSplit L v hv hH hres _ hGℓ
  obtain ⟨D, C, hω⟩ := quasiSplitIntegerApartmentExistence L v hv hH _ hqs _ _ hT
  exact ⟨hGℓ, D, C, hω⟩

set_option maxHeartbeats 600000 in
private theorem exists_upstairsMetric_fixed
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (L : Type u) [Field L] [Algebra (inertiaFixedField F) L]
    [FiniteDimensional (inertiaFixedField F) L]
    (v : Valuation L (WithZero (Multiplicative ℤ))) (hv : Function.Surjective v)
    (e : ℕ) (he : ∀ a : inertiaFixedField F,
      v (algebraMap (inertiaFixedField F) L a) = MaximalUnramified.valuation F a ^ e)
    {G H : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (Bℓ : IntegerValuationBuildingData v G) (B'ℓ : IntegerValuationBuildingData v H)
    (f : G ⟶ H) (x : Bℓ.ReducedBuilding) :
    ∃ m : MetricSpace B'ℓ.ReducedBuilding,
      letI := m
      CompleteSpace B'ℓ.ReducedBuilding ∧
        Langlands.Geometry.Metric.KP.IsNonpositivelyCurved B'ℓ.ReducedBuilding ∧
        IsIsometricSMul (rationalPoints H) B'ℓ.ReducedBuilding ∧
        B'ℓ.apartment.IsRootDistanceMetric m ∧
        ∃ y₁ : B'ℓ.ReducedBuilding,
          Bℓ.enlargedStabilizer (x, 0) ≤
            (B'ℓ.enlargedStabilizer (y₁, 0)).comap (rationalPoints.map f) := by
  let : ValuativeRel L := ValuativeRel.ofValuation v
  have : v.Compatible := Valuation.Compatible.ofValuation v
  have hunit := exists_order_one_of_surjective hv
  obtain ⟨m, hmC, hmNP, hmIso, hmRoot⟩ := B'ℓ.exists_completeRootDistanceMetric hunit
  let : MetricSpace B'ℓ.ReducedBuilding := m
  have : CompleteSpace B'ℓ.ReducedBuilding := hmC
  have : IsIsometricSMul (rationalPoints H) B'ℓ.ReducedBuilding := hmIso
  obtain ⟨a⟩ : Nonempty B'ℓ.Apartment := inferInstance
  have hba := MaximalUnramified.isAlgebraicallyBounded_oneStabilizer_of_extension F L v he hv
    B'ℓ (B'ℓ.apartmentMap a)
  have hbx := MaximalUnramified.isAlgebraicallyBounded_oneStabilizer_of_extension F L v he hv
    Bℓ x
  obtain ⟨y₁, hy₁⟩ := Bℓ.exists_enlargedStabilizer_le_comap_of_bounded B'ℓ f
    hmNP (B'ℓ.hasCommonApartments hunit) x a hbx
    (hba.mono (B'ℓ.sharpFixer_le_oneStabilizer a))
  exact ⟨m, hmC, hmNP, hmIso, hmRoot, y₁, hy₁⟩

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 900000 in
private theorem exists_adaptedPartner (hAdapted : HenselianAbsolutelySpecialAdaptedStatement.{u})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom G.X.hom]
    [IsAffineHom H.X.hom] (f : G ⟶ H) (hf : IsClosedSubgroup f)
    (B : MaximalUnramified.BuildingData F G) (B' : MaximalUnramified.BuildingData F H)
    (A : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
    (aG : A.toGrp ⟶ G) (haG : IsSplitComponent aG) (Z : TorusCentralizerTorusData B.i)
    (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) (t : T.toGrp ⟶ G)
    (s : B.S ⟶ T) (ht : IsMaximalTorus t)
    (T' : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) (t' : T'.toGrp ⟶ H)
    (s' : B'.S ⟶ T') (ht' : IsMaximalTorus t')
    (L : Type u) [Field L] [Algebra (inertiaFixedField F) L]
    [FiniteDimensional (inertiaFixedField F) L] [IsGalois (inertiaFixedField F) L]
    (v : Valuation L (WithZero (Multiplicative ℤ))) (hv : Function.Surjective v)
    (e : ℕ) (he : ∀ a : inertiaFixedField F,
      v (algebraMap (inertiaFixedField F) L a) = MaximalUnramified.valuation F a ^ e)
    (hT : IsMaximalSplitTorus
      (T := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).map t))
    (hT' : IsMaximalSplitTorus
      (T := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).obj T')
      ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).map t'))
    [Mono ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).map t).hom.hom.left]
    [Mono ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).map t').hom.hom.left]
    (DG : KPApartmentData
      (S := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).map t)
      (IntegerValuation.order v))
    (DH : KPApartmentData
      (S := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).obj T')
      ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).map t')
      (IntegerValuation.order v))
    (θG : B.ReducedBuilding → DG.ReducedBuilding)
    (θH : B'.ReducedBuilding → DH.ReducedBuilding)
    (hθG : IsGaloisScalarExtension L v t B s DG e θG)
    (hθH : IsGaloisScalarExtension L v t' B' s' DH e θH)
    (hGℓ : IsConnectedReductive (baseChanged (inertiaFixedField F) L G))
    (CG : CentralizerDatum
      (S := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).map t))
    (hωG : IntegerValuation.IsOmegaCompatible v DG CG)
    (hHℓ : IsConnectedReductive (baseChanged (inertiaFixedField F) L H))
    (CH : CentralizerDatum
      (S := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).obj T')
      ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).map t'))
    (hωH : IntegerValuation.IsOmegaCompatible v DH CH)
    (x : B.ReducedBuilding)
    (hx : IsAbsolutelySpecial
      (quasiSplitScalarExtensions (MaximalUnramified.valuation_surjective F)
        (MaximalUnramified.valuationSubring_isHenselian F) Z
        (MaximalUnramified.isQuasiSplit F B.isConnectedReductive)) x) :
    ∃ y : B'.ReducedBuilding, IsAdaptedPair B B' f aG (x, 0) (y, 0) := by
  obtain ⟨m, hmC, hmNP, hmIso, hmRoot, y₁, hy₁⟩ := exists_upstairsMetric_fixed F L v hv e he
    (⟨hGℓ, _, _, hT, DG, CG, hωG⟩ :
      IntegerValuationBuildingData v (baseChanged (inertiaFixedField F) L G))
    (⟨hHℓ, _, _, hT', DH, CH, hωH⟩ :
      IntegerValuationBuildingData v (baseChanged (inertiaFixedField F) L H))
    ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).map f) (θG x)
  let : MetricSpace DH.ReducedBuilding := m
  have : CompleteSpace DH.ReducedBuilding := hmC
  have : IsIsometricSMul (rationalPoints (baseChanged (inertiaFixedField F) L H))
      DH.ReducedBuilding := hmIso
  have h1 := hAdapted F G H f hf B B' A aG haG Z T t s ht T' t' s' ht' L v hv e he hT hT'
  have h2 := h1 DG DH θG θH hθG hθH
  have h3 := h2 hGℓ CG hωG hHℓ CH hωH
  have h4 := h3 hmNP hmRoot
  have h := h4 x y₁ hx ⟨0, 0, hy₁⟩
  obtain ⟨y, hy⟩ := h.1.exists
  exact ⟨y, h.2 y hy 0 0⟩

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 900000 in
private theorem exists_absolutelySpecial_adaptedPair
    (hSpecial : QuasiSplitAbsolutelySpecialStatement.{u}) :
    HenselianAbsolutelySpecialExistenceStatement.{u} := by
  intro F _ _ _ _ G H _ _ f hf B B' A aG haG Z
  have hvK := MaximalUnramified.valuation_surjective F
  have hHK := MaximalUnramified.valuationSubring_isHenselian F
  obtain ⟨x, hx⟩ :=
    (hSpecial (inertiaFixedField F) G (MaximalUnramified.valuation F) hvK hHK
      (MaximalUnramified.isQuasiSplit F B.isConnectedReductive) B Z).2
  obtain ⟨T, t, s, hs, htor, htc, hself, _⟩ :=
    MaximalUnramified.exists_centralizer_torus_for_adapted F B
  obtain ⟨T', t', s', hs', htor', htc', hself', _⟩ :=
    MaximalUnramified.exists_centralizer_torus_for_adapted F B'
  obtain ⟨L, hfin, hgal, hsplit, hsplit'⟩ :=
    MaximalUnramified.exists_common_finiteGalois_splitting F T.toGrp T'.toGrp htor htor'
  obtain ⟨v, hv, e, he⟩ :
      ∃ (v : Valuation L (WithZero (Multiplicative ℤ))) (_ : Function.Surjective v) (e : ℕ),
        ∀ a : inertiaFixedField F,
          v (algebraMap (inertiaFixedField F) L a) = MaximalUnramified.valuation F a ^ e :=
    ⟨henselianExtensionValuation hvK hHK L, henselianExtensionValuation_surjective hvK hHK L,
      henselianRamificationIndex hvK hHK L, henselianExtensionValuation_algebraMap hvK hHK L⟩
  have ht := isMaximalTorus_of_torusCentralizer_eq htor htc hself
  have ht' := isMaximalTorus_of_torusCentralizer_eq htor' htc' hself'
  have hT : IsMaximalSplitTorus
      (T := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).map t) :=
    (isMaximalTorus_baseChange_of_torusCentralizer_eq L htor htc hself).isMaximalSplitTorus
      hsplit
  have hT' : IsMaximalSplitTorus
      (T := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).obj T')
      ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).map t') :=
    (isMaximalTorus_baseChange_of_torusCentralizer_eq L htor' htc' hself').isMaximalSplitTorus
      hsplit'
  have := mono_of_isMaximalSplitTorus hT
  have := mono_of_isMaximalSplitTorus hT'
  obtain ⟨hH, hres⟩ :=
    MaximalUnramified.valuationSubring_henselian_and_residue_isAlgClosed_of_pow F L v e he
  obtain ⟨hGℓ, DG, CG, hωG⟩ :=
    exists_extensionApartmentData F G B.isConnectedReductive T t L v hv hH hres hT
  obtain ⟨hHℓ, DH, CH, hωH⟩ :=
    exists_extensionApartmentData F H B'.isConnectedReductive T' t' L v hv hH hres hT'
  obtain ⟨θG, hθG, _⟩ := (galoisScalarExtension F G B T t s hs ht L v hv e he hT DG).1
  obtain ⟨θH, hθH, _⟩ := (galoisScalarExtension F H B' T' t' s' hs' ht' L v hv e he hT' DH).1
  obtain ⟨y, hy⟩ := exists_adaptedPartner henselianAbsolutelySpecialAdapted F G H f hf B B' A aG haG Z T t s ht
    T' t' s' ht' L v hv e he hT hT' DG DH θG θH hθG hθH hGℓ CG hωG hHℓ CH hωH x hx
  exact ⟨(x, 0), (y, 0), hx, hy⟩

/-- KP Proposition 14.8.4, existence: over the maximal unramified extension of a nonarchimedean
local field, for a closed embedding `f : G ⟶ H` with building data on both sides, a split
component `aG` of the source and a centralizer torus datum `Z`, some adapted pair of enlarged
building points has a source point that is absolutely special for the quasi-split scalar-extension
family of `Z`. -/
theorem henselianAbsolutelySpecialExistence :
    HenselianAbsolutelySpecialExistenceStatement.{u} :=
  exists_absolutelySpecial_adaptedPair quasiSplitAbsolutelySpecial

end Langlands.Geometry.Building
