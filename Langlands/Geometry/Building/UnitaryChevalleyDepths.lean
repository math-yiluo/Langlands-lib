import Langlands.Geometry.Building.AlgebraicSU3RootCoordinatesConstruction
import Langlands.Geometry.Building.PinnedChevalleyWeylFixing
import Langlands.Geometry.Building.QuasiSplitHenselianUnitaryDepths

/-! # Unitary depths at the Chevalley point of a simple-root fiber -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.Geometry.Building Langlands.FieldTheory Langlands.BruhatTits

namespace Langlands.GroupScheme.GaloisCompatiblePinningData

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (B : IntegerValuationBuildingData v G)
  (P : GaloisCompatiblePinningData k K G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion) (hjc : IsClosedSubgroup P.inclusion)

/-- The torus of the pinning as the represented centralizer of the building's split torus. -/
def centralizerDatum (s : B.S.toGrp ⟶ P.torus.toGrp) (hs : s ≫ P.inclusion = B.i) :
    CentralizerDatum B.i where
  Z := P.torus.toGrp
  j := P.inclusion
  s := s
  comp_eq := hs
  isClosedSubgroup := hjc
  isRepresentedBy := hj
  bijective := Cartan.restrictionEvaluation_bijective_of_torusCentralizer
    B.isConnectedReductive B.isMaximalSplitTorus hjc hj hs

end Langlands.GroupScheme.GaloisCompatiblePinningData

namespace Langlands.Geometry.Building.AlgebraicSU3RootCoordinates

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (B : IntegerValuationBuildingData v G)
  (P : GaloisCompatiblePinningData k K G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion) (hjc : IsClosedSubgroup P.inclusion)

local notation "bK" => algebraBaseMap k K
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange bK) P.torus
local notation "G_K" => baseChanged k K G
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange bK) P.inclusion

local instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom bK)
  infer_instance

local instance : Mono (j_K : (T_K).toGrp ⟶ G_K).hom.hom.left :=
  P.isMaximalTorus_baseChange.2.1.mono

set_option maxHeartbeats 600000 in
/-- A unitary coordinate chart realizes the prolonged field depth at the relative
Chevalley point when its Weyl point fixes the split Chevalley origin. -/
theorem val_positive_chevalleyPoint_of_split_fixed
    {i : B.S.toGrp ⟶ G} (hi : i = B.i)
    {s : B.S.toGrp ⟶ P.torus.toGrp} (hs : s ≫ P.inclusion = i)
    {a : characterLattice B.S} (ha : a ∈ relativeRoots i)
    (D : AlgebraicSU3RootCoordinates (Z := P.torus) i P.inclusion s a)
    (hn : D.rho (RankOneCoordinateMatrices.su3WeylPoint
      (SU3Root.fieldInvolution D.base D.extension)) ∈ normalizerPoints i)
    (nK : normalizerPoints (T := T_K) j_K)
    (hext : nK.val = rationalExtend k K G (D.rho (RankOneCoordinateMatrices.su3WeylPoint
      (SU3Root.fieldInvolution D.base D.extension))))
    (hfix : nK • (henselianSplitChevalleyOrigin hv hH P).val =
      (henselianSplitChevalleyOrigin hv hH P).val)
    (p : SU3Root.rationalParameters D.base D.extension) :
    (B.chevalleyPoint hv hH P hj hjc).val a (D.positive.equiv p) =
      SU3Root.Parameters.depthA (henselianSeparableAddValuation v hH D.extension) p := by
  subst i
  let Z := P.centralizerDatum B hj hjc s hs
  have hZ : IsTorus Z.Z := ⟨K, inferInstance, inferInstance, P.isSplitTorus_baseChange⟩
  let : IsAffineHom B.S.toGrp.X.hom := B.isMaximalSplitTorus.1.1.isAffineHom
  let : IsAffine B.S.toGrp.X.left := isAffine_of_isAffineHom B.S.toGrp.X.hom
  let : IsClosedImmersion P.inclusion.hom.hom.left := hjc
  let : IsAffine Z.Z.X.left := isAffine_of_isAffineHom P.inclusion.hom.hom.left
  have hnK := B.chevalleyPoint_smul_eq_of_splitChevalleyOrigin hv hH P hj hjc
    (D.weylNormalizer Z hZ hn) nK hext hfix
  exact D.val_positive_of_fixed Z hZ B.apartment
    (B.isOmegaCompatible.of_centralizerDatum v Z) B.isConnectedReductive B.isMaximalSplitTorus
    ha hn (IntegerValuation.isNormCalibrated_henselianSeparableAddValuation hH D.extension)
    (SU3Root.henselianSeparableAddValuation_quadratic_bar k D.base D.extension v hH)
    (B.chevalleyPoint hv hH P hj hjc) hnK p

end Langlands.Geometry.Building.AlgebraicSU3RootCoordinates

namespace Langlands.GroupScheme.SimpleRootFiber

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  {S T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffineHom T.toGrp.X.hom] [LocallyOfFiniteType T.toGrp.X.hom]
  (f : S ⟶ T) (j : T.toGrp ⟶ G)

local notation "bK" => algebraBaseMap k K
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange bK) T
local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange bK) G
local notation "f_K" => CategoryTheory.Functor.map (CommGroupScheme.baseChange bK) f

local instance unitaryChevalleyDepthsIsAffineHom : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom bK)
  infer_instance

attribute [local instance] rootsGaloisAction

variable {J : Type u} [Finite J]
  {P : RootDatum J
    (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T))
    (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T))}
  (hP : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
    ((GroupScheme.baseChange (algebraBaseMap k K)).map j) P)
  (hf : IsMaximalSplitTorus (CommGroupScheme.groupHom f ≫ j))
  (hcent : (torusCentralizer (CommGroupScheme.groupHom f ≫ j)).IsRepresentedBy j)
  (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T).toGrp)
  [P.IsReduced]
  (ν : cocharacterLattice S)
  (hν : IsGenericCocharacter (CommGroupScheme.groupHom f ≫ j) ν)
  [FiniteDimensional k K]
  (hGK : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap k K)).obj G))
  (hi : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
    ((GroupScheme.baseChange (algebraBaseMap k K)).map j))
  [IsGalois k K] (hjc : IsClosedSubgroup j) [Smooth G.X.hom]
  {a : characterLattice S} (ha : a ∈ simpleRelativeRoots (CommGroupScheme.groupHom f ≫ j) ν)
  (h2a : 2 • a ∈ relativeRoots (CommGroupScheme.groupHom f ≫ j))
  [Mono (CommGroupScheme.groupHom f ≫ j).hom.hom.left]
  (hR : HasRelativeRootSystem (CommGroupScheme.groupHom f ≫ j))
  [Fintype (fiberSet k K f j hP hf hcent hT ν hν hGK hi a)]
  (hProd : Langlands.Geometry.Building.SplitRelativeRootGroupProductStatement.{u})
  (hAdj : AdjacentSimpleRootSpecialLinearStatement.{u})

local notation "Dₚ" => fiberPinning k K f j hP hf hcent hT ν hν hGK hi
local notation "Oₐ" => fiberSet k K f j hP hf hcent hT ν hν hGK hi a
local notation "L₀" => fiberField k K f j hP hf hcent hT ν hν hGK hi ha
local notation "E₀" => pairField k K f j hP hf hcent hT ν hν hGK hi hjc ha h2a
local notation "Dπ" => fiberPartnerData k K f j hP hf hcent hT ν hν hGK hi hjc ha h2a
local notation "τₐ" => fiberEmbedding k K f j hP hf hcent hT ν hν hGK hi hjc ha
local notation "β₀" => baseRoot k K f j hP hf hcent hT ν hν hGK hi ha
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange bK) j
local notation "C" => fiberSU3Coordinates k K f j hP hf hcent hT ν hν hGK hi hjc ha h2a hR hProd hAdj
local notation "w" => RankOneCoordinateMatrices.su3WeylPoint (SU3Root.fieldInvolution E₀ L₀)

local notation "TₚK" =>
  CategoryTheory.Functor.obj (CommGroupScheme.baseChange bK) (GaloisCompatiblePinningData.torus Dₚ)
local notation "jₚK" =>
  CategoryTheory.Functor.map (GroupScheme.baseChange bK) (GaloisCompatiblePinningData.inclusion Dₚ)

variable {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The extension of the unitary Weyl image for a simple fiber is an upper normalizer
point fixing the split Chevalley origin of the fiber pinning. -/
theorem exists_fiberSU3Coordinates_weyl_smul_splitChevalleyOrigin :
    letI : Mono (jₚK : (TₚK).toGrp ⟶ G_K).hom.hom.left := (Dₚ).isMaximalTorus_baseChange.2.1.mono
    ∃ nK : normalizerPoints (T := TₚK) (jₚK : (TₚK).toGrp ⟶ G_K),
      nK.val = rationalExtend k K G ((C).rho w) ∧
      nK • (henselianSplitChevalleyOrigin hv hH Dₚ).val =
        (henselianSplitChevalleyOrigin hv hH Dₚ).val := by
  have hw : rationalExtend k K G ((C).rho w) =
      (Dπ).pairOrbitSL3 hAdj (Dₚ).rootMaps (fun _ => SplitPinning.gramSL3) := by
    change rationalExtend k K G
      (fiberUnitaryRho k K f j hP hf hcent hT ν hν hGK hi hjc ha h2a hAdj w) = _
    unfold fiberUnitaryRho
    rw [SplitPinning.rationalExtend_unitaryRho]
    congr 1
    funext a
    have hw' : ((SU3Root.fixedSpecialUnitaryEquiv (SU3Root.fieldInvolution E₀ L₀)).symm w).1 =
        SplitPinning.gramSL3 := Subtype.ext rfl
    rw [hw', SplitPinning.map_gramSL3]
  obtain ⟨n, hfix, heq⟩ := (Dπ).exists_pairOrbitSL3_gramSL3_smul_chevalleyApartmentOrigin
    (p := (Dₚ).pinning) (Dₚ).pinning.chevalleyGroup (henselianSeparableAddValuation v hH K)
    (fun t => Multiplicative.toAdd (henselianUnitsOrder v hH K t))
    (henselianUnitsOrder_coe v hH K) (three_le_encard_range_henselianSeparableAddValuation v hH K hv)
    hAdj (Dₚ).rootMaps
  let nK : normalizerPoints (T := TₚK) (jₚK : (TₚK).toGrp ⟶ G_K) :=
    ⟨n.val, SplitPinning.mem_normalizerPoints_baseChange_of_pinning k K j
      (Dₚ).pinning (Dₚ).torusIso (Dₚ).inclusion_eq n.property⟩
  refine ⟨nK, heq.trans hw.symm, ?_⟩
  exact (Dₚ).chevalleyOrigin_smul_eq_of_pinning (Dₚ).pinning.chevalleyGroup
    (henselianSeparableAddValuation v hH K) (fun t => Multiplicative.toAdd (henselianUnitsOrder v hH K t))
    (henselianUnitsOrder_coe v hH K) (three_le_encard_range_henselianSeparableAddValuation v hH K hv)
    n nK rfl hfix

end Langlands.GroupScheme.SimpleRootFiber
