import Langlands.Geometry.Building.ChevalleyPinningFieldExtension
import Langlands.Geometry.Building.ChevalleyPinningRescaling
import Langlands.Geometry.Building.RootApartmentFieldDescent

/-! # Chevalley origins in a tower of splitting fields -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace Langlands.FieldTheory

namespace Langlands.Geometry.Building

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000

section Split

open QuasiSplitAdjointTorusLattice

private local instance baseChangeAffine {S U : Scheme.{u}} (b : U ⟶ S)
    (H : GroupScheme S) [IsAffineHom H.X.hom] :
    IsAffineHom ((GroupScheme.baseChange b).obj H).X.hom := by
  change IsAffineHom (Limits.pullback.snd H.X.hom b)
  exact MorphismProperty.pullback_snd _ _ inferInstance

private theorem castOrder_carrier {F : Type u} [Field F]
    {S : CommGroupScheme (Spec (CommRingCat.of F))}
    {H : GroupScheme (Spec (CommRingCat.of F))} {j : S.toGrp ⟶ H}
    [IsAffineHom H.X.hom] [Mono j.hom.hom.left]
    {o o' : Fˣ → ℝ} (h : o = o') (D : KPApartmentData j o) :
    (h ▸ D : KPApartmentData j o').carrier = D.carrier := by
  cases h
  rfl

private theorem compare_fieldRestrictedPoint
    {F M : Type u} [Field F] [Field M] [Algebra F M]
    {S : CommGroupScheme (Spec (CommRingCat.of F))}
    {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [Smooth H.X.hom] {j : S.toGrp ⟶ H} [Mono j.hom.hom.left]
    [Mono ((GroupScheme.baseChange (algebraBaseMap F M)).map j).hom.hom.left]
    (hH : IsConnectedReductive H) (hS : IsSplitTorus S.toGrp)
    (hj : IsMaximalTorus j) (hE : RelativeRoot.HasOppositeFactorPairs j)
    (ω : Mˣ →* Multiplicative ℝ)
    (hω : ∃ t : Fˣ, (ω (Units.map (algebraMap F M).toMonoidHom t)).toAdd ≠ 0)
    {order : Fˣ → ℝ} (hadd : ∀ a b, order (a * b) = order a + order b)
    (horder : (fun t : Fˣ => (ω (Units.map (algebraMap F M).toMonoidHom t)).toAdd) = order)
    (D : KPApartmentData j order)
    (E : KPApartmentData (S := (CommGroupScheme.baseChange (algebraBaseMap F M)).obj S)
      ((GroupScheme.baseChange (algebraBaseMap F M)).map j) (fun t => (ω t).toAdd))
    (x : D.Apartment) (y : E.Apartment)
    (s : Set (characterLattice S)) (hs : ∀ χ ∈ relativeRoots j, χ ∈ Submodule.span ℤ s)
    (hval : ∀ χ ∈ s, ∃ g : rationalPoints H,
      (RootFunctionFamily.fieldRestrict y.val) χ g = x.val χ g ∧ x.val χ g ≠ ⊤) :
    RootFunctionFamily.fieldRestrict y.val = x.val := by
  let R := KPApartmentData.fieldRestrict j hS hE ω hω E
  let z := KPApartmentData.fieldRestrictPoint j hS hE ω hω E y
  let R' : KPApartmentData j order := horder ▸ R
  have hcarrier : R'.carrier = R.carrier := castOrder_carrier horder R
  have hRD : R' = D := R'.eq_of_isMaximalTorus_of_isSplitTorus hH hS hj hadd D
  let z' : D.Apartment := ⟨z.val, hRD ▸ (hcarrier.symm ▸ z.mem)⟩
  exact congrArg (fun t : D.Apartment => t.val) (D.eq_of_value_eq_of_span z' x s hs hval)

variable {k K L : Type u} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
  [IsGalois k K] [IsGalois k L] [Algebra.IsAlgebraic K L]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (P : GaloisCompatiblePinningData k K G)

local notation "Q" => P.extendSplittingField (L := L)
local notation "T_K" => (CommGroupScheme.baseChange (algebraBaseMap k K)).obj P.torus
local notation "G_K" => (GroupScheme.baseChange (algebraBaseMap k K)).obj G
local notation "G_L" => (GroupScheme.baseChange (algebraBaseMap k L)).obj G
local notation "G_KL" => (GroupScheme.baseChange (algebraBaseMap K L)).obj G_K
local notation "j_K" => (GroupScheme.baseChange (algebraBaseMap k K)).map P.inclusion
local notation "e_T" => torusTowerIso k K L P.torus
local notation "e_G" => groupTowerIso k K L G
local notation "o_K" => henselianSplitChevalleyOrigin hv hH P
local notation "o_L" => henselianSplitChevalleyOrigin hv hH Q
local notation "orderK" => henselianUnitsOrder v hH K
local notation "orderL" => henselianUnitsOrder v hH L

/-- The extended split origin, transported to the iterated base change and
restricted to the smaller splitting field. -/
def henselianSplitChevalleyOriginTowerRestriction : RootFunctionFamily T_K G_K :=
  RootFunctionFamily.fieldRestrict (k := K)
    (RootFunctionFamily.transportEquiv e_T e_G (o_L).val)

private local instance splitMono : Mono (j_K).hom.hom.left :=
  P.isMaximalTorus_baseChange.2.1.mono

omit [IsGalois k L] in
private theorem extended_simpleChar (a : P.pinning.base.support) :
    characterLattice.congr e_T (simpleChar Q (P.extendedSimpleEquiv (L := L) a)) =
      characterLattice.baseChange (algebraBaseMap K L) T_K (simpleChar P a) := by
  change (e_T).inv ≫ ((P.extendedTorusIso (L := L)).inv ≫
      characterLattice.baseChange (algebraBaseMap K L) P.pinning.torus
        (P.pinning.rootDatum.root a)) = _
  rw [GaloisCompatiblePinningData.extendedTorusIso]
  change (e_T).inv ≫ ((e_T).hom ≫ (CommGroupScheme.baseChange (algebraBaseMap K L)).map
      P.torusIso.inv) ≫ _ = _
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact (characterLattice.baseChange_precomp (algebraBaseMap K L) P.torusIso.inv
    (P.pinning.rootDatum.root a)).symm

private def rootMapUnitPoint {M : Type u} [Field M]
    {H : GroupScheme (Spec (CommRingCat.of M))}
    (m : VectorGroup.groupScheme (CommRingCat.of M) 1 ⟶ H) : rationalPoints H :=
  VectorGroup.scalarPoint (CommRingCat.of M) (Over.mk (𝟙 (Spec (CommRingCat.of M))))
    ((Scheme.ΓSpecIso (CommRingCat.of M)).inv 1) ≫ m.hom.hom

private theorem rootMapUnitPoint_comp {M : Type u} [Field M]
    {H J : GroupScheme (Spec (CommRingCat.of M))}
    (m : VectorGroup.groupScheme (CommRingCat.of M) 1 ⟶ H) (f : H ⟶ J) :
    rootMapUnitPoint (m ≫ f) = rationalPoints.map f (rootMapUnitPoint m) := by
  simp only [rootMapUnitPoint, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

private theorem fieldRestrict_transport_value
    {F M : Type u} [Field F] [Field M] [Algebra F M]
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {U : CommGroupScheme (Spec (CommRingCat.of M))}
    {H : GroupScheme (Spec (CommRingCat.of F))} {J : GroupScheme (Spec (CommRingCat.of M))}
    (e : U ≅ (CommGroupScheme.baseChange (algebraBaseMap F M)).obj T)
    (f : J ≅ (GroupScheme.baseChange (algebraBaseMap F M)).obj H)
    (φ : RootFunctionFamily U J) (χ : characterLattice T) (g : rationalPoints H)
    (χ' : characterLattice U) (g' : rationalPoints J)
    (hχ : characterLattice.congr e χ' = characterLattice.baseChange (algebraBaseMap F M) T χ)
    (hg : rationalPoints.map f.symm.hom (baseChangeBasePoint (algebraBaseMap F M) H g) = g') :
    RootFunctionFamily.fieldRestrict (k := F) (RootFunctionFamily.transportEquiv e f φ) χ g =
      φ χ' g' := by
  rw [RootFunctionFamily.fieldRestrict_apply, rationalExtend_eq_baseChangeBasePoint,
    RootFunctionFamily.transportEquiv_apply, ← hχ, AddEquiv.symm_apply_apply]
  exact congrArg (φ χ') hg

private def extendedRootHom (a : P.pinning.base.support) :
    VectorGroup.groupScheme (CommRingCat.of L) 1 ⟶ G_L :=
  (P.extendedRootMaps (P.extendedSimpleEquiv (L := L) a)).hom

private def scalarExtendedRootHom (a : P.pinning.base.support) :
    VectorGroup.groupScheme (CommRingCat.of L) 1 ⟶ G_KL :=
  ((P.rootMaps a).fieldBaseChange (F := L)).hom

omit [IsGalois k K] [IsGalois k L] in
private theorem extendedRootHom_eq (a : P.pinning.base.support) :
    extendedRootHom P a = scalarExtendedRootHom P a ≫ (e_G).symm.hom :=
  congrArg
    (fun x : (P.extendedSplitPinning (L := L)).NormalizedRootParametrization
      (P.extendedSimpleEquiv (L := L) a) => x.hom)
    (P.extendedRootMaps_apply (L := L) a)

omit [IsGalois k K] [IsGalois k L] [Algebra k L] [IsScalarTower k K L] in
private theorem scalarExtendedRootHom_unitPoint (a : P.pinning.base.support) :
    rootMapUnitPoint (scalarExtendedRootHom (L := L) P a) =
      baseChangeBasePoint (algebraBaseMap K L) G_K (P.rootMaps a).unitPoint :=
  (P.rootMaps a).baseChangeBasePoint_unitPoint.symm

omit [IsGalois k K] [IsGalois k L] in
private theorem extendedUnitPoint_transport (a : P.pinning.base.support) :
    rationalPoints.map (e_G).symm.hom (rootMapUnitPoint (scalarExtendedRootHom (L := L) P a)) =
      rootMapUnitPoint (extendedRootHom P a) :=
  (rootMapUnitPoint_comp (scalarExtendedRootHom P a) (e_G).symm.hom).symm.trans
    (congrArg rootMapUnitPoint (extendedRootHom_eq P a).symm)

omit [IsGalois k K] [IsGalois k L] in
private theorem extended_unitPoint (a : P.pinning.base.support) :
    rationalPoints.map (e_G).symm.hom
      (baseChangeBasePoint (algebraBaseMap K L) G_K (P.rootMaps a).unitPoint) =
      rootMapUnitPoint (extendedRootHom P a) :=
  (congrArg (rationalPoints.map (e_G).symm.hom) (scalarExtendedRootHom_unitPoint P a).symm).trans
    (extendedUnitPoint_transport P a)

omit [IsAffineHom G.X.hom] [Algebra.IsAlgebraic K L] in
private theorem henselianUnitsOrder_tower (t : Kˣ) :
    (orderL (Units.map (algebraMap K L).toMonoidHom t)).toAdd = (orderK t).toAdd := by
  apply WithTop.coe_injective
  rw [← henselianUnitsOrder_coe, ← henselianUnitsOrder_coe]
  exact henselianSeparableAddValuation_algHom v hH L (IsScalarTower.toAlgHom k K L) (t : K)

include hv in
omit [IsAffineHom G.X.hom] [Algebra.IsAlgebraic K L] in
private theorem henselianUnitsOrder_tower_nontrivial :
    ∃ t : Kˣ, (orderL (Units.map (algebraMap K L).toMonoidHom t)).toAdd ≠ 0 := by
  obtain ⟨a, ha⟩ := hv (WithZero.exp (-1 : ℤ))
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact WithZero.exp_ne_zero ha.symm
  let t : kˣ := Units.mk0 a ha0
  refine ⟨Units.map (algebraMap k K).toMonoidHom t, ?_⟩
  rw [henselianUnitsOrder_tower hH, henselianUnitsOrder_algebraMap]
  simp [t, IntegerValuation.order, IntegerValuation.orderUnits_toAdd, ha]

omit [Algebra k L] [IsScalarTower k K L] in
private theorem splitOrigin_unitValue (a : P.pinning.base.support) :
    (o_K).val (simpleChar P a) (P.rootMaps a).unitPoint = 0 := by
  change (o_K).val (simpleChar P a) ((P.rootMaps a).toRootParametrization.rationalPoint 1) = 0
  rw [henselianSplitChevalleyOrigin_simpleValue, AddValuation.map_one]

omit [Algebra k L] [IsScalarTower k K L] in
private theorem splitOrigin_rootHomUnitValue (a : P.pinning.base.support) :
    (o_K).val (simpleChar P a) (rootMapUnitPoint (P.rootMaps a).hom) = 0 :=
  splitOrigin_unitValue hv hH P a

private theorem extendedOrigin_upperUnitValue (a : P.pinning.base.support) :
    (o_L).val (simpleChar Q (P.extendedSimpleEquiv (L := L) a))
      (rootMapUnitPoint (extendedRootHom P a)) = 0 :=
  splitOrigin_rootHomUnitValue hv hH Q (P.extendedSimpleEquiv (L := L) a)

private theorem extendedOrigin_unitValue (a : P.pinning.base.support) :
    henselianSplitChevalleyOriginTowerRestriction (L := L) hv hH P
      (simpleChar P a) (P.rootMaps a).unitPoint = 0 := by
  exact (fieldRestrict_transport_value (F := K) (M := L) (T := T_K) (H := G_K)
    (U := (CommGroupScheme.baseChange (algebraBaseMap k L)).obj P.torus) (J := G_L)
    e_T e_G (o_L).val (simpleChar P a) (P.rootMaps a).unitPoint
    (simpleChar Q (P.extendedSimpleEquiv (L := L) a)) (rootMapUnitPoint (extendedRootHom P a))
    (extended_simpleChar P a) (extended_unitPoint P a)).trans
      (extendedOrigin_upperUnitValue hv hH P a)

private theorem compare_simpleUnitValues :
    ∀ χ ∈ Set.range (simpleChar P), ∃ g : rationalPoints G_K,
      henselianSplitChevalleyOriginTowerRestriction (L := L) hv hH P χ g = (o_K).val χ g ∧
      (o_K).val χ g ≠ ⊤ := by
  rintro _ ⟨a, rfl⟩
  have hK := splitOrigin_unitValue hv hH P a
  exact ⟨(P.rootMaps a).unitPoint, (extendedOrigin_unitValue hv hH P a).trans hK.symm,
    fun h => WithTop.zero_ne_top (hK.symm.trans h)⟩

local notation "j_L" => (GroupScheme.baseChange (algebraBaseMap k L)).map P.inclusion
local notation "j_KL" => (GroupScheme.baseChange (algebraBaseMap K L)).map j_K
local notation "T_KL" => (CommGroupScheme.baseChange (algebraBaseMap K L)).obj T_K

private local instance largeSplitMono : Mono (j_L).hom.hom.left :=
  (Q).isMaximalTorus_baseChange.2.1.mono

private local instance iteratedSplitMono : Mono (j_KL).hom.hom.left := by
  let : Mono (j_K).hom.hom := Over.mono_of_mono_left _
  change Mono ((Over.pullback (algebraBaseMap K L)).map (j_K).hom.hom).left
  infer_instance

private def transportedApartment :
    KPApartmentData (S := T_KL) j_KL (fun t => (orderL t).toAdd) :=
  (henselianChevalleyApartment hv hH Q).transport e_T e_G
    (torusTowerIso_square k K L P.torus P.inclusion)

private def transportedOrigin : (transportedApartment (L := L) hv hH P).Apartment :=
  (henselianChevalleyApartment hv hH Q).apartmentTransportEquiv e_T e_G
    (torusTowerIso_square k K L P.torus P.inclusion) o_L

private theorem transportedOrigin_val :
    (transportedOrigin (L := L) hv hH P).val = RootFunctionFamily.transportEquiv e_T e_G (o_L).val :=
  rfl

private theorem transportedOrigin_values :
    ∀ χ ∈ Set.range (simpleChar P), ∃ g : rationalPoints G_K,
      (RootFunctionFamily.fieldRestrict (k := K)
        ((transportedOrigin (L := L) hv hH P).val)) χ g = (o_K).val χ g ∧
      (o_K).val χ g ≠ ⊤ := by
  rw [transportedOrigin_val]
  exact compare_simpleUnitValues hv hH P

omit [IsGalois k K] in
private theorem splitOppositeFactorPairs : RelativeRoot.HasOppositeFactorPairs (T := T_K) j_K := by
  have h := rootRankOneFactorization K G_K P.pinning.isConnectedReductive T_K j_K
    (P.isMaximalTorus_baseChange.isMaximalSplitTorus P.isSplitTorus_baseChange)
  exact fun a ha g hg hg1 => (h a ha g hg hg1).1.exists

private theorem compare_transportedOrigin :
    RootFunctionFamily.fieldRestrict (k := K)
      (transportedOrigin (L := L) hv hH P).val = (o_K).val := by
  let : Smooth (G_K).X.hom := P.pinning.isConnectedReductive.smooth
  have hord : (fun t : Kˣ => (orderL (Units.map (algebraMap K L).toMonoidHom t)).toAdd) =
      fun t => (orderK t).toAdd :=
    funext (henselianUnitsOrder_tower hH)
  have hadd (x y : Kˣ) : (orderK (x * y)).toAdd = (orderK x).toAdd + (orderK y).toAdd := by
    rw [map_mul, toAdd_mul]
  exact compare_fieldRestrictedPoint (F := K) (M := L) (S := T_K) (H := G_K) (j := j_K)
    (order := fun t => (orderK t).toAdd)
    P.pinning.isConnectedReductive
    P.isSplitTorus_baseChange P.isMaximalTorus_baseChange (splitOppositeFactorPairs P) orderL
    (henselianUnitsOrder_tower_nontrivial (K := K) (L := L) hv hH) hadd hord
    (henselianChevalleyApartment hv hH P) (transportedApartment (L := L) hv hH P)
    o_K (transportedOrigin (L := L) hv hH P)
    (Set.range (simpleChar P))
    (P.pinning.mem_span_simpleRoots_of_torusIso P.torusIso P.inclusion_eq)
    (transportedOrigin_values hv hH P)

/-- In a tower of splitting fields, the split Chevalley origin of the extended pinning
restricts to the original split Chevalley origin. -/
theorem henselianSplitChevalleyOrigin_fieldRestrict :
    henselianSplitChevalleyOriginTowerRestriction (L := L) hv hH P = (o_K).val := by
  rw [henselianSplitChevalleyOriginTowerRestriction, ← transportedOrigin_val,
    compare_transportedOrigin]

end Split

end Langlands.Geometry.Building
