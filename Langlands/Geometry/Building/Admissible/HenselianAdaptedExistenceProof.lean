import Langlands.Geometry.Building.Admissible.AdaptedSplittingField
import Langlands.Geometry.Building.Admissible.HenselianAdaptedExistenceStatement
import Langlands.Geometry.Building.Admissible.HenselianAdaptedProof
import Langlands.Geometry.Building.Admissible.HenselianAdaptedStatement
import Langlands.Geometry.Building.Admissible.ScalarExtensionProof
import Langlands.Geometry.Building.Admissible.ScalarExtensionSpecialPoint
import Langlands.Geometry.Building.QuasiSplitDerivativeAffineRootsProof
import Langlands.Geometry.Building.QuasiSplitIntegerApartmentExistenceProof
import Langlands.Geometry.Building.SpecialPointExistence
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Rational.CentralizerCompatiblePinning
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Langlands.GroupScheme.Reductive.RootDatumExistence

/-! # Constructing adapted points over the maximal unramified field -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Geometry.Building

open IntegerValuationBuildingData

private instance adaptedExtensionAffine {k L : Type u} [Field k] [Field L] [Algebra k L]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged k L G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap k L))
  infer_instance

set_option maxHeartbeats 600000 in
/-- Over the finite extension, the base change is connected reductive and carries an
apartment class of the split maximal torus with a compatible centralizer. -/
private theorem exists_extensionApartmentData (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G)
    (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) (t : T.toGrp ⟶ G)
    (ℓ : Type u) [Field ℓ] [Algebra (inertiaFixedField F) ℓ]
    [FiniteDimensional (inertiaFixedField F) ℓ]
    (vℓ : Valuation ℓ (WithZero (Multiplicative ℤ))) (hv : Function.Surjective vℓ)
    (e : ℕ) (he : ∀ a : inertiaFixedField F,
        vℓ (algebraMap (inertiaFixedField F) ℓ a) = MaximalUnramified.valuation F a ^ e)
    (hT : IsMaximalSplitTorus
        (T := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).obj T)
        ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map t))
    [Mono ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map t).hom.hom.left] :
    ∃ (_ : IsConnectedReductive (baseChanged (inertiaFixedField F) ℓ G))
      (D : KPApartmentData
        (S := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).obj T)
        ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map t)
        (IntegerValuation.order vℓ))
      (C : CentralizerDatum
        (S := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).obj T)
        ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map t)),
      IntegerValuation.IsOmegaCompatible vℓ D C := by
  have hGℓ := connectedReductiveFieldExtensionStatement (inertiaFixedField F) ℓ G hG
  obtain ⟨hH, hres⟩ :=
    MaximalUnramified.valuationSubring_henselian_and_residue_isAlgClosed_of_pow F ℓ vℓ e he
  have hqs := Langlands.GroupScheme.henselianDiscreteQuasiSplit ℓ vℓ hv hH hres _ hGℓ
  obtain ⟨D, C, hω⟩ := quasiSplitIntegerApartmentExistence ℓ vℓ hv hH _ hqs _ _ hT
  exact ⟨hGℓ, D, C, hω⟩

set_option maxHeartbeats 600000 in
/-- Over the finite extension, the target building carries the complete invariant root metric,
and the image of the norm-one stabilizer of a source point fixes a target point. -/
private theorem exists_upstairsMetric_fixed (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (ℓ : Type u) [Field ℓ] [Algebra (inertiaFixedField F) ℓ]
    [FiniteDimensional (inertiaFixedField F) ℓ]
    (vℓ : Valuation ℓ (WithZero (Multiplicative ℤ))) (hv : Function.Surjective vℓ)
    (e : ℕ) (he : ∀ a : inertiaFixedField F,
        vℓ (algebraMap (inertiaFixedField F) ℓ a) = MaximalUnramified.valuation F a ^ e)
    {G H : GroupScheme (Spec (CommRingCat.of ℓ))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (Bℓ : IntegerValuationBuildingData vℓ G) (B'ℓ : IntegerValuationBuildingData vℓ H)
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
  let : ValuativeRel ℓ := ValuativeRel.ofValuation vℓ
  have : vℓ.Compatible := Valuation.Compatible.ofValuation vℓ
  have hunit := exists_order_one_of_surjective hv
  obtain ⟨m, hmC, hmNP, hmIso, hmRoot⟩ := B'ℓ.exists_completeRootDistanceMetric hunit
  let : MetricSpace B'ℓ.ReducedBuilding := m
  have : CompleteSpace B'ℓ.ReducedBuilding := hmC
  have : IsIsometricSMul (rationalPoints H) B'ℓ.ReducedBuilding := hmIso
  obtain ⟨a⟩ : Nonempty B'ℓ.Apartment := inferInstance
  have hba := MaximalUnramified.isAlgebraicallyBounded_oneStabilizer_of_extension F ℓ vℓ he hv
    B'ℓ (B'ℓ.apartmentMap a)
  have hbx := MaximalUnramified.isAlgebraicallyBounded_oneStabilizer_of_extension F ℓ vℓ he hv
    Bℓ x
  obtain ⟨y₁, hy₁⟩ := Bℓ.exists_enlargedStabilizer_le_comap_of_bounded B'ℓ f
    hmNP (B'ℓ.hasCommonApartments hunit) x a hbx
    (hba.mono (B'ℓ.sharpFixer_le_oneStabilizer a))
  exact ⟨m, hmC, hmNP, hmIso, hmRoot, y₁, hy₁⟩

set_option maxHeartbeats 800000 in
private theorem exists_specialScalarExtensionPoint (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom G.X.hom]
    (B : MaximalUnramified.BuildingData F G)
    {T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} (t : T.toGrp ⟶ G)
    (s : B.S ⟶ T) (hs : CommGroupScheme.groupHom s ≫ t = B.i)
    (ht : IsMaximalTorus t) (hc : torusCentralizer B.i = SubgroupFunctor.range t)
    (ℓ : Type u) [Field ℓ] [Algebra (inertiaFixedField F) ℓ]
    [FiniteDimensional (inertiaFixedField F) ℓ] [IsGalois (inertiaFixedField F) ℓ]
    (v : Valuation ℓ (WithZero (Multiplicative ℤ))) (hv : Function.Surjective v)
    (hωσ : ∀ (σ : ℓ ≃ₐ[inertiaFixedField F] ℓ) (c : ℓˣ),
      IntegerValuation.order v (Units.map σ.toMonoidHom c) = IntegerValuation.order v c)
    (H : Subgroup (ℓ ≃ₐ[inertiaFixedField F] ℓ))
    (hH : ∀ σ ∈ H, ∀ χ, characterLattice.galoisRepresentation (inertiaFixedField F) ℓ T σ χ = χ)
    (hZ : ∀ c : ℓ, c ≠ 0 → (∀ σ ∈ H, σ c = c) →
      ∃ n : ℤ, IntegerValuation.additiveOrder v c = (((4 * n : ℤ) : ℝ) : WithTop ℝ))
    (hGℓ : IsConnectedReductive (baseChanged (inertiaFixedField F) ℓ G))
    (hTℓ : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).obj T).toGrp)
    (htℓ : IsMaximalTorus
      (T := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map t))
    [monoT : Mono
      ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map t).hom.hom.left]
    (D : KPApartmentData
      (S := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map t) (IntegerValuation.order v))
    (C : CentralizerDatum
      (S := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map t))
    (hω : IntegerValuation.IsOmegaCompatible v D C)
    (e : ℕ) (he : 0 < e) (θ : B.ReducedBuilding → D.ReducedBuilding)
    (hθInj : Function.Injective θ) (hθ : IsGaloisScalarExtension ℓ v t B s D e θ) :
    ∃ x : B.ReducedBuilding, B.apartment.IsSpecialBuildingPoint x ∧ D.IsSpecialBuildingPoint (θ x) := by
  have : Smooth G.X.hom := B.isConnectedReductive.smooth
  let C₀ : TorusCentralizerTorusData B.i :=
    ⟨T, t, ht.1, ht.2.1, ⟨IsClosedSubgroup.mono_overHom (i := t) ht.2.1, hc.symm⟩⟩
  let hS := B.isMaximalSplitTorus.isSplitSubtorus.1
  let P := C₀.galoisCompatiblePinningData (K := ℓ) hS B.isConnectedReductive rootDatumExistence hTℓ
  let : Mono ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map
      P.inclusion).hom.hom.left := monoT
  have hqs := MaximalUnramified.isQuasiSplit F B.isConnectedReductive
  have hderiv := quasiSplitDerivativeAffineRoots (inertiaFixedField F)
    (MaximalUnramified.valuation F) (MaximalUnramified.valuation_surjective F)
    (MaximalUnramified.valuationSubring_isHenselian F) G hqs B.S B.i B.isMaximalSplitTorus
    B.apartment B.centralizer B.isOmegaCompatible
  obtain ⟨x, hx⟩ :=
    (B.isAffineRootSystemWithRankZero_affineRoots (MaximalUnramified.exists_order_eq_one F)).exists_isSpecialPoint
  refine ⟨B.apartmentMap x, B.apartment.isSpecialBuildingPoint_apartmentMap hx, ?_⟩
  exact isSpecialPoint_scalarExtended_of_divisible_order B P s v hv hqs ht hs hGℓ hTℓ htℓ D C hω
    hωσ H hH hZ hderiv e he θ hθInj hθ x hx

set_option maxHeartbeats 900000 in
/-- For a source point special over both fields, an upstairs fixed point of the image of its
norm-one stabilizer projects to an adapted partner. -/
private theorem adaptedPair_of_specialPoint (hAdapted : HenselianAdaptedStatement.{u})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom G.X.hom]
    [IsAffineHom H.X.hom] (f : G ⟶ H) (hf : IsClosedSubgroup f)
    (B : MaximalUnramified.BuildingData F G) (B' : MaximalUnramified.BuildingData F H)
    (A : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
    (aG : A.toGrp ⟶ G) (haG : IsSplitComponent aG)
    (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) (t : T.toGrp ⟶ G)
    (s : B.S ⟶ T) (ht : IsMaximalTorus t)
    (T' : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) (t' : T'.toGrp ⟶ H)
    (s' : B'.S ⟶ T') (ht' : IsMaximalTorus t')
    (ℓ : Type u) [Field ℓ] [Algebra (inertiaFixedField F) ℓ]
    [FiniteDimensional (inertiaFixedField F) ℓ] [IsGalois (inertiaFixedField F) ℓ]
    (vℓ : Valuation ℓ (WithZero (Multiplicative ℤ))) (hv : Function.Surjective vℓ)
    (e : ℕ) (he : ∀ a : inertiaFixedField F,
        vℓ (algebraMap (inertiaFixedField F) ℓ a) = MaximalUnramified.valuation F a ^ e)
    (hT : IsMaximalSplitTorus
        (T := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).obj T)
        ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map t))
    (hT' : IsMaximalSplitTorus
        (T := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).obj T')
        ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map t'))
    [Mono ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map t).hom.hom.left]
    [Mono ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map t').hom.hom.left]
    (DG : KPApartmentData
        (S := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).obj T)
        ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map t)
        (IntegerValuation.order vℓ))
    (DH : KPApartmentData
        (S := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).obj T')
        ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map t')
        (IntegerValuation.order vℓ))
    (θG : B.ReducedBuilding → DG.ReducedBuilding)
    (θH : B'.ReducedBuilding → DH.ReducedBuilding)
    (hθG : IsGaloisScalarExtension ℓ vℓ t B s DG e θG)
    (hθH : IsGaloisScalarExtension ℓ vℓ t' B' s' DH e θH)
    (hGℓ : IsConnectedReductive (baseChanged (inertiaFixedField F) ℓ G))
    (CG : CentralizerDatum
        (S := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).obj T)
        ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map t))
    (hωG : IntegerValuation.IsOmegaCompatible vℓ DG CG)
    (hHℓ : IsConnectedReductive (baseChanged (inertiaFixedField F) ℓ H))
    (CH : CentralizerDatum
        (S := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).obj T')
        ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map t'))
    (hωH : IntegerValuation.IsOmegaCompatible vℓ DH CH)
    [MetricSpace DH.ReducedBuilding] [CompleteSpace DH.ReducedBuilding]
    [IsIsometricSMul (rationalPoints (baseChanged (inertiaFixedField F) ℓ H)) DH.ReducedBuilding]
    (hNP : Langlands.Geometry.Metric.KP.IsNonpositivelyCurved DH.ReducedBuilding)
    (hRoot : DH.IsRootDistanceMetric inferInstance)
    (x : B.ReducedBuilding) (y₁ : DH.ReducedBuilding)
    (hx : B.apartment.IsSpecialBuildingPoint x)
    (hxℓ : DG.IsSpecialBuildingPoint (θG x))
    (hy₁ : (⟨hGℓ, _, _, hT, DG, CG, hωG⟩ :
        IntegerValuationBuildingData vℓ (baseChanged (inertiaFixedField F) ℓ G)).enlargedStabilizer
          (θG x, 0) ≤
        ((⟨hHℓ, _, _, hT', DH, CH, hωH⟩ :
          IntegerValuationBuildingData vℓ (baseChanged (inertiaFixedField F) ℓ H)).enlargedStabilizer
            (y₁, 0)).comap (rationalPoints.map
              ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map f))) :
    ∃ (x : B.EnlargedBuilding) (y : B'.EnlargedBuilding), IsAdaptedPair B B' f aG x y := by
  have h1 := hAdapted F G H f hf B B' A aG haG T t s ht T' t' s' ht' ℓ vℓ hv e he hT hT'
  have h2 := h1 DG DH θG θH hθG hθH
  have h3 := h2 hGℓ CG hωG hHℓ CH hωH
  have h4 := h3 hNP hRoot
  have h5 := h4 x y₁ hx hxℓ ⟨0, 0, hy₁⟩
  exact ⟨(x, 0), (h5.1.exists.choose, 0), h5.2 _ h5.1.exists.choose_spec 0 0⟩

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 900000 in
private theorem adaptedExistence_aux
    (hScalar : GaloisScalarExtensionStatement.{u}) (hAdapted : HenselianAdaptedStatement.{u}) :
    HenselianAdaptedExistenceStatement.{u} := by
  intro F _ _ _ _ G H _ _ f hf B B' A aG haG
  obtain ⟨T, t, s, hs, htor, htc, hself, hcent⟩ :=
    MaximalUnramified.exists_centralizer_torus_for_adapted F B
  obtain ⟨T', t', s', hs', htor', htc', hself', _⟩ :=
    MaximalUnramified.exists_centralizer_torus_for_adapted F B'
  obtain ⟨E, hfinE, _, hsplitE, hsplitE'⟩ :=
    MaximalUnramified.exists_common_finiteGalois_splitting F T.toGrp T'.toGrp htor htor'
  obtain ⟨L, hEL, hfinL, hgalL, v, hv, e, he0, he, hωσ, hZ⟩ :=
    MaximalUnramified.exists_galois_refinement_with_divisible_order F E
  have hsplit := WeilProductRestriction.isSplitTorus_of_le hEL hsplitE
  have hsplit' := WeilProductRestriction.isSplitTorus_of_le hEL hsplitE'
  let E_L : IntermediateField (inertiaFixedField F) L := IntermediateField.restrict hEL
  let eE : E ≃ₐ[inertiaFixedField F] E_L := IntermediateField.restrictAlgEquiv hEL
  have hsplitE_L : IsSplitTorus
      ((CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) E_L)).obj T).toGrp :=
    WeilProductRestriction.isSplitTorus_of_algEquiv eE hsplitE
  have hH : ∀ σ ∈ E_L.fixingSubgroup, ∀ χ,
      characterLattice.galoisRepresentation (inertiaFixedField F) L T σ χ = χ :=
    fun σ hσ => WeilProductRestriction.galoisRepresentation_eq_self_of_mem_fixingSubgroup
      (k := inertiaFixedField F) (L := L) T E_L hsplitE_L hσ
  have ht := isMaximalTorus_of_torusCentralizer_eq htor htc hself
  have ht' := isMaximalTorus_of_torusCentralizer_eq htor' htc' hself'
  have htℓ := isMaximalTorus_baseChange_of_torusCentralizer_eq L htor htc hself
  have hT : IsMaximalSplitTorus
      (T := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).map t) :=
    htℓ.isMaximalSplitTorus hsplit
  have hT' : IsMaximalSplitTorus
      (T := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).obj T')
      ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).map t') :=
    (isMaximalTorus_baseChange_of_torusCentralizer_eq L htor' htc' hself').isMaximalSplitTorus
      hsplit'
  have := mono_of_isMaximalSplitTorus hT
  have := mono_of_isMaximalSplitTorus hT'
  obtain ⟨hGℓ, DG, CG, hωG⟩ :=
    exists_extensionApartmentData F G B.isConnectedReductive T t L v hv e he hT
  obtain ⟨hHℓ, DH, CH, hωH⟩ :=
    exists_extensionApartmentData F H B'.isConnectedReductive T' t' L v hv e he hT'
  have hscalarG := hScalar F G B T t s hs ht L v hv e he hT DG
  obtain ⟨θG, hθG, _⟩ := hscalarG.1
  obtain ⟨θH, hθH, _⟩ := (hScalar F H B' T' t' s' hs' ht' L v hv e he hT' DH).1
  obtain ⟨x, hx, hxℓ⟩ := exists_specialScalarExtensionPoint F B t s hs ht hcent L v hv
    hωσ E_L.fixingSubgroup hH hZ hGℓ hsplit htℓ DG CG hωG e he0 θG (hscalarG.2 θG hθG) hθG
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
  exact adaptedPair_of_specialPoint hAdapted F G H f hf B B' A aG haG T t s ht T' t' s' ht'
    L v hv e he hT hT' DG DH θG θH hθG hθH hGℓ CG hωG hHℓ CH hωH hmNP hmRoot x y₁ hx hxℓ hy₁

/-- Given the Henselian closest-point construction, adapted pairs exist. -/
theorem henselianAdaptedExistence_of_henselianAdapted
    (hAdapted : HenselianAdaptedStatement.{u}) : HenselianAdaptedExistenceStatement.{u} :=
  adaptedExistence_aux galoisScalarExtension hAdapted

/-- **KP Proposition 14.8.4** (existence) over `K = F^ur`: for a closed immersion `f : G ⟶ H`
of `K`-groups with building data over the normalized valuation of `K` and the split component
`aG` of `G`, some pair of enlarged points `(x̃, ỹ)` is adapted. -/
theorem henselianAdaptedExistence : HenselianAdaptedExistenceStatement.{u} :=
  henselianAdaptedExistence_of_henselianAdapted henselianAdapted

end Langlands.Geometry.Building
