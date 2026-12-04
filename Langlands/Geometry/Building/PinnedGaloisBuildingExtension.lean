import Langlands.Geometry.Building.HenselianExtensionValuation
import Langlands.Geometry.Building.IntegerValuationCommonApartmentsProof
import Langlands.Geometry.Building.QuasiSplitChevalleyApartment
import Langlands.Geometry.Building.SplitGaloisExtension

/-! # The pinning-induced scalar extension to a finite Galois splitting field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison Langlands.FieldTheory
open Langlands.GroupScheme.SU3Root

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Geometry.Building

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsGalois k K] [FiniteDimensional k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (P : GaloisCompatiblePinningData k K G)

local notation "b" => algebraBaseMap k K
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) P.torus
local notation "G_K" => baseChanged k K G
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) P.inclusion
local notation "v_K" => henselianExtensionValuation hv hH K
local notation "e" => henselianRamificationIndex hv hH K
private instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance
private instance : Mono (j_K).hom.hom.left := by
  let : IsClosedImmersion (j_K).hom.hom.left := P.isMaximalTorus_baseChange.2.1
  infer_instance

local notation "ω" => henselianSeparableAddValuation v hH K
local notation "ν" => (fun x : Kˣ => Multiplicative.toAdd (henselianUnitsOrder v hH K x))
local notation "ω'" => henselianSeparableAddValuation v_K (henselianExtensionValuation_henselian hv hH K) K
local notation "ν'" => IntegerValuation.order v_K

private theorem normalizedOrder (x : Kˣ) : ω' (x : K) = (ν' x : WithTop ℝ) := by
  simpa only [Algebra.algebraMap_self_apply, IntegerValuation.order, IntegerValuation.orderUnits_toAdd] using
    henselianSeparableAddValuation_base v_K (henselianExtensionValuation_henselian hv hH K) K x.ne_zero

private theorem normalizedRange : 3 ≤ (Set.range ω').encard :=
  three_le_encard_range_henselianSeparableAddValuation v_K
    (henselianExtensionValuation_henselian hv hH K) K (henselianExtensionValuation_surjective hv hH K)

private theorem normalizedValue (x : K) : ω' x = scaleTop (e : ℝ) (ω x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [AddValuation.map_zero, AddValuation.map_zero, scaleTop_top]
  · have h := henselianSeparableAddValuation_base v_K (henselianExtensionValuation_henselian hv hH K) K hx
    rw [Algebra.algebraMap_self_apply] at h
    exact h.trans (henselianExtensionValuation_log hv hH K hx)

/-- The upper split apartment of the same pinning, at the integer-normalized extension. -/
abbrev normalizedSplitChevalleyApartment : KPApartmentData (S := T_K) j_K ν' :=
  P.chevalleyApartment P.pinning.chevalleyGroup ω' ν' (normalizedOrder hv hH) (normalizedRange hv hH)

/-- The unadjusted point of the same pinning at the upper integer normalization. -/
def normalizedSplitChevalleyOrigin : (normalizedSplitChevalleyApartment hv hH P).Apartment :=
  P.chevalleyOrigin P.pinning.chevalleyGroup ω' ν' (normalizedOrder hv hH) (normalizedRange hv hH)

/-- The actual two origins use the same split root coordinates and differ by the
positive ramification factor in their values. -/
theorem normalizedSplitChevalleyOrigin_scale (a : characterLattice T_K) (g : rationalPoints G_K) :
    (normalizedSplitChevalleyOrigin hv hH P).val a g =
      scaleTop (e : ℝ) ((henselianSplitChevalleyOrigin hv hH P).val a g) := by
  obtain ⟨a, rfl⟩ := (characterLattice.congr P.torusIso).surjective a
  unfold normalizedSplitChevalleyOrigin henselianSplitChevalleyOrigin
  rw [P.chevalleyOrigin_value, P.chevalleyOrigin_value]
  exact P.pinning.chevalleyApartmentOrigin_scale P.pinning.chevalleyGroup
    (henselianUnitsOrder_coe v hH K) (normalizedOrder hv hH)
    (three_le_encard_range_henselianSeparableAddValuation v hH K hv) (normalizedRange hv hH)
    (normalizedValue hv hH) a g

namespace IntegerValuationBuildingData

variable [Smooth G.X.hom] [LocallyOfFiniteType G.X.hom]
  (B : IntegerValuationBuildingData v G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion) (hjc : IsClosedSubgroup P.inclusion)

local notation "s" => (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus)
local notation "hs" => torusCentralizerFactor_comp B.i hj
local notation "o" => B.chevalleyPoint hv hH P hj hjc
local notation "D" => henselianChevalleyApartment hv hH P
local notation "E" => normalizedSplitChevalleyApartment hv hH P
local notation "o_K" => henselianSplitChevalleyOrigin hv hH P
local notation "o_K'" => normalizedSplitChevalleyOrigin hv hH P

omit [Smooth G.X.hom] [IsGalois k K] [FiniteDimensional k K] in
include hjc in
private theorem factorIsLargest : IsLargestSplitSubtorus (CommGroupScheme.groupHom s) := by
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType P.torus.toGrp.X.hom := hjc.locallyOfFiniteType
  have : IsAffine P.torus.toGrp.X.left := isAffine_of_isAffineHom P.torus.toGrp.X.hom
  have h : IsMaximalSplitTorus (CommGroupScheme.groupHom s ≫ P.inclusion) := (hs).symm ▸ B.isMaximalSplitTorus
  exact (h.of_comp hjc).isLargestSplitSubtorus

private theorem ePositive : 0 < (e : ℝ) := by
  exact_mod_cast (henselianRamificationIndex_spec hv hH K).1

omit [IsGalois k K] [FiniteDimensional k K] [Smooth G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem splitOpposite : RelativeRoot.HasOppositeFactorPairs (T := T_K) j_K := by
  have hrank := rootRankOneFactorization K G_K P.pinning.isConnectedReductive T_K j_K
    (P.isMaximalTorus_baseChange.isMaximalSplitTorus P.isSplitTorus_baseChange)
  exact fun a ha g hg hg1 => (hrank a ha g hg hg1).1.exists

omit [Smooth G.X.hom] [LocallyOfFiniteType G.X.hom] in
include hv in
private theorem hasCommonApartments_of_surjective : B.apartment.HasCommonApartments := by
  apply B.hasCommonApartments
  obtain ⟨x, hx⟩ := hv (WithZero.exp (-1 : ℤ))
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact WithZero.zero_ne_coe hx
  refine ⟨Units.mk0 x hx0, ?_⟩
  simp only [IntegerValuation.order, IntegerValuation.orderUnits_toAdd, Units.val_mk0, hx,
    WithZero.log_exp, neg_neg, Int.cast_one]

local notation "mapOfPinning" => B.splitReducedExtension P.inclusion s hs P.isSplitTorus_baseChange
  D o o_K (splitOpposite P) v_K E o_K' e (ePositive hv hH)
  (normalizedSplitChevalleyOrigin_scale hv hH P) hjc hj (factorIsLargest P B hj hjc)
  (galoisAction_henselianSplitChevalleyOrigin hv hH P) rfl

/-- The injective scalar extension from the original reduced building to the reduced
building of the normalized, pinned split apartment over the Galois extension. -/
def pinnedGaloisBuildingExtension : B.ReducedBuilding ↪ (E).ReducedBuilding := by
  letI : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  refine ⟨mapOfPinning, ?_⟩
  exact B.splitReducedExtension_injective P.inclusion s hs P.isSplitTorus_baseChange
    D o o_K (galoisAction_henselianSplitChevalleyOrigin hv hH P) (splitOpposite P) rfl
    v_K E o_K' e (ePositive hv hH) (normalizedSplitChevalleyOrigin_scale hv hH P)
    hjc hj (factorIsLargest P B hj hjc)
    (P.isMaximalTorus_baseChange.isMaximalSplitTorus P.isSplitTorus_baseChange)
    (hasCommonApartments_of_surjective hv B) P.pinning.isConnectedReductive

/-- The extension sends the descended unadjusted pinning point to the unadjusted
split pinning point at the integer normalization of the upper field. -/
@[simp]
theorem pinnedGaloisBuildingExtension_origin :
    B.pinnedGaloisBuildingExtension hv hH P hj hjc (B.apartmentMap o) = (E).apartmentMap o_K' := by
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  change mapOfPinning (B.apartmentMap o) = _
  rw [splitReducedExtension_apartment, splitApartmentExtension_origin]

/-- This pinning-induced map satisfies the existing Galois scalar extension predicate
on the normalized source and split target buildings. -/
theorem isGaloisScalarExtension_pinnedGaloisBuildingExtension :
    IsGaloisScalarExtension K v_K P.inclusion B s E e (B.pinnedGaloisBuildingExtension hv hH P hj hjc) := by
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  exact B.isGaloisScalarExtension_splitReducedExtension P.inclusion s hs P.isSplitTorus_baseChange
    D o o_K (galoisAction_henselianSplitChevalleyOrigin hv hH P) (splitOpposite P) rfl
    v_K E o_K' e (ePositive hv hH) (normalizedSplitChevalleyOrigin_scale hv hH P)
    hjc hj (factorIsLargest P B hj hjc)


/-- The apartment chart of the pinning-induced extension: the affine map sending the
descended unadjusted point to the normalized split point, with linear part the ramification
index times the natural cocharacter map. -/
def pinnedApartmentExtension : B.Apartment →ᵃ[ℝ] (E).Apartment := by
  letI : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  exact B.splitApartmentExtension P.inclusion s hs P.isSplitTorus_baseChange E o o_K' (e : ℝ)

/-- On the apartment the extension is the chart `pinnedApartmentExtension`. -/
theorem pinnedGaloisBuildingExtension_apartment (x : B.Apartment) :
    B.pinnedGaloisBuildingExtension hv hH P hj hjc (B.apartmentMap x) =
      (E).apartmentMap (B.pinnedApartmentExtension hv hH P hj hjc x) := by
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  change mapOfPinning (B.apartmentMap x) = _
  rw [splitReducedExtension_apartment]
  rfl

/-- The extension intertwines the rational-point actions through extension of scalars. -/
theorem pinnedGaloisBuildingExtension_smul (g : rationalPoints G) (x : B.ReducedBuilding) :
    B.pinnedGaloisBuildingExtension hv hH P hj hjc (g • x) =
      rationalExtend k K G g • B.pinnedGaloisBuildingExtension hv hH P hj hjc x :=
  (B.isGaloisScalarExtension_pinnedGaloisBuildingExtension hv hH P hj hjc).equivariant g x

omit [Smooth G.X.hom] in
/-- The image of the chart is the whole Galois-fixed part of the normalized split
apartment. -/
theorem range_pinnedApartmentExtension :
    Set.range (B.pinnedApartmentExtension hv hH P hj hjc) =
      {y | ∀ σ : K ≃ₐ[k] K, RootFunctionFamily.galoisAction k K P.torus G σ y.val = y.val} := by
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  have hT : IsTorus P.torus.toGrp := IsTorus.of_baseChange
    (K := K) (T := P.torus.toGrp) P.isSplitTorus_baseChange.isTorus
  exact B.range_splitApartmentExtension_normalized P.inclusion s hs P.isSplitTorus_baseChange
    D o o_K (galoisAction_henselianSplitChevalleyOrigin hv hH P) v_K E o_K' e (ePositive hv hH)
    (normalizedSplitChevalleyOrigin_scale hv hH P) hjc (factorIsLargest P B hj hjc) hT

include hjc in
/-- On any compatible upper apartment of this split torus, there is a unique
injective map satisfying the Galois characterization. The split apartment
class is independent of the model used to present it. -/
theorem existsUnique_pinnedGaloisBuildingExtension
    (A : KPApartmentData (S := T_K) j_K (IntegerValuation.order v_K)) :
    ∃! f : B.ReducedBuilding → A.ReducedBuilding,
      Function.Injective f ∧ IsGaloisScalarExtension K v_K P.inclusion B s A e f := by
  have hadd (x y : Kˣ) : ν' (x * y) = ν' x + ν' y := by
    simp only [IntegerValuation.order, map_mul, toAdd_mul, Int.cast_add]
  have hA : A = E := A.eq_of_isMaximalTorus_of_isSplitTorus
    P.pinning.isConnectedReductive P.isSplitTorus_baseChange P.isMaximalTorus_baseChange hadd E
  subst A
  let F := B.pinnedGaloisBuildingExtension hv hH P hj hjc
  refine ⟨F, ⟨F.injective, B.isGaloisScalarExtension_pinnedGaloisBuildingExtension hv hH P hj hjc⟩, ?_⟩
  intro f hf
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  have hT : IsTorus P.torus.toGrp := IsTorus.of_baseChange
    (K := K) (T := P.torus.toGrp) P.isSplitTorus_baseChange.isTorus
  change f = mapOfPinning
  exact B.eq_splitReducedExtension_of_isGaloisScalarExtension P.inclusion s hs P.isSplitTorus_baseChange
    D o o_K (galoisAction_henselianSplitChevalleyOrigin hv hH P) (splitOpposite P) rfl
    v_K E o_K' e (ePositive hv hH) (normalizedSplitChevalleyOrigin_scale hv hH P)
    hjc hj (factorIsLargest P B hj hjc)
    (P.isMaximalTorus_baseChange.isMaximalSplitTorus P.isSplitTorus_baseChange)
    hT P.pinning.isConnectedReductive hf.2

include hj hjc in
/-- For any apartment class of the split torus at a valuation equal to the integer
normalization of the prolonged valuation, the pinning-induced extension gives an
equivariant embedding whose apartment chart has the whole Galois-fixed apartment as
image. -/
theorem exists_pinnedExtension_of_eq (w : Valuation K (WithZero (Multiplicative ℤ)))
    (hw : henselianExtensionValuation hv hH K = w)
    (A : KPApartmentData (S := T_K) j_K (IntegerValuation.order w)) :
    ∃ (H : B.ReducedBuilding ↪ A.ReducedBuilding) (β : B.Apartment → A.Apartment),
      (∀ (g : rationalPoints G) (x : B.ReducedBuilding),
        H (g • x) = rationalExtend k K G g • H x) ∧
      (∀ x : B.Apartment, H (B.apartmentMap x) = A.apartmentMap (β x)) ∧
      Set.range β = {y | ∀ σ : K ≃ₐ[k] K,
        RootFunctionFamily.galoisAction k K P.torus G σ y.val = y.val} := by
  subst hw
  have hadd (x y : Kˣ) : ν' (x * y) = ν' x + ν' y := by
    simp only [IntegerValuation.order, map_mul, toAdd_mul, Int.cast_add]
  have hA : A = E := A.eq_of_isMaximalTorus_of_isSplitTorus
    P.pinning.isConnectedReductive P.isSplitTorus_baseChange P.isMaximalTorus_baseChange hadd E
  subst hA
  exact ⟨B.pinnedGaloisBuildingExtension hv hH P hj hjc, B.pinnedApartmentExtension hv hH P hj hjc,
    B.pinnedGaloisBuildingExtension_smul hv hH P hj hjc,
    B.pinnedGaloisBuildingExtension_apartment hv hH P hj hjc,
    B.range_pinnedApartmentExtension hv hH P hj hjc⟩

end IntegerValuationBuildingData
end Langlands.Geometry.Building
