import Langlands.Representation.RealReductive.CartanFullLeviCover
import Langlands.Representation.RealReductive.CartanLeviCoverWeyl

/-! # Weyl transport between the full Levi and its zero component -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Classical RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (h𝔥 : R.IsThetaStableCartan 𝔥)
  (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  (hLie : ZeroLeviLieAlgebraStatement.{u, v})

local notation "L" => P.leviGroup
local notation "M" => P.zeroLevi
local notation "B" => P.leviCartan 𝔥
local notation "B₀" => P.zeroLeviCartan hLie 𝔥
local notation "H" => RealReductiveGroup.cartanSubgroup L B
local notation "H₀" => RealReductiveGroup.cartanSubgroup M B₀
local notation "NL" => Subgroup.normalizer (H : Set (RealReductiveGroup.zeroGroup L))
local notation "NM" => Subgroup.normalizer (H₀ : Set (RealReductiveGroup.zeroGroup M))
local notation "e" => P.leviZeroSliceEquiv.toMulEquiv

include h𝔥 hSplit in
private theorem leviCartan_map : (H).map (e).toMonoidHom = H₀ :=
  Subgroup.ext fun m => by
    rw [Subgroup.mem_map_equiv, ← P.leviZeroSliceEquiv_mem_cartanSubgroup h𝔥 hSplit hLie]
    exact Iff.of_eq (congrArg (· ∈ H₀) ((e).apply_symm_apply m))

/-- The two Levi Cartans have the same normalizer on their identified zero slices. -/
def leviCartanNormalizerEquiv : NL ≃* NM :=
  ((e).subgroupMap NL).trans (MulEquiv.subgroupCongr
    ((Subgroup.map_equiv_normalizer_eq H (e)).trans
      (congrArg (fun K : Subgroup (M).zeroGroup => Subgroup.normalizer (K : Set (M).zeroGroup))
        (P.leviCartan_map h𝔥 hSplit hLie))))

local notation "eN" => P.leviCartanNormalizerEquiv h𝔥 hSplit hLie

@[simp] theorem coe_leviCartanNormalizerEquiv (n : NL) :
    ((eN n : NM) : (M).zeroGroup) = e (n : (L).zeroGroup) := rfl

/-- The corresponding normalizers give equivalent Weyl groups. -/
def leviCartanWeylGroupEquiv : (L).cartanWeylGroup B ≃* (M).cartanWeylGroup B₀ :=
  QuotientGroup.congr ((H).subgroupOf NL) ((H₀).subgroupOf NM) (eN) (by
    ext m
    simp only [← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv, Subgroup.mem_subgroupOf]
    have he := P.leviZeroSliceEquiv_mem_cartanSubgroup h𝔥 hSplit hLie
      ((eN).symm m : (L).zeroGroup)
    change e ((eN).symm m : (L).zeroGroup) ∈ H₀ ↔ _ at he
    rw [← P.coe_leviCartanNormalizerEquiv h𝔥 hSplit hLie, MulEquiv.apply_symm_apply] at he
    exact he.symm)

@[simp] theorem leviCartanWeylGroupEquiv_mk (n : NL) :
    P.leviCartanWeylGroupEquiv h𝔥 hSplit hLie (n : (L).cartanWeylGroup B) =
      (eN n : (M).cartanWeylGroup B₀) := rfl

variable (hL : P.leviGroup.IsInnerType) (hM : P.zeroLevi.IsInnerType) (hI : R.IsInnerType)
  {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}

local notation "S" => P.fullLeviPositiveSystem Φ
local notation "S₀" => P.zeroLeviPositiveSystem hLie h𝔥 hSplit Φ
local notation "ΦI" => Φ.filter (R.IsImaginaryCartanRoot 𝔥)
local notation "hB" => And.left (P.leviCartan_isElliptic h𝔥 hSplit)
local notation "hB₀" => IsCompactCartan.isThetaStableCartan M
  (P.zeroLeviCartan_isCompactCartan hLie h𝔥 hSplit)
local notation "t" => RealReductiveGroup.normalizerTransport L hL hB
local notation "t₀" => RealReductiveGroup.normalizerTransport M hM hB₀
local notation "tG" => R.normalizerTransport hI h𝔥
local notation "liftN" => P.zeroLeviCartanNormalizer hLie h𝔥 hSplit hM hI
local notation "r" => fun α : 𝔥 →ₗ[ℝ] ℂ => LinearMap.comp α P.leviCartanInclusion

include hL hM hI in
private theorem normalizerTransport_comp_leviCartanInclusion (n : NL) (α : 𝔥 →ₗ[ℝ] ℂ) :
    r (tG (liftN (eN n)) α) = t n (r α) := by
  ext X
  simp only [LinearMap.comp_apply, normalizerTransport, cartanRootTransport_apply]
  congr 1

include hL hM hI in
private theorem fullLeviPositiveDifference_eq_image (n : NL) :
    (S).image (t n) \ S = ((ΦI).image (tG (liftN (eN n))) \ ΦI).image r := by
  have hr : Function.Injective r := fun _ _ hab => LinearMap.ext fun X =>
    DFunLike.congr_fun hab (P.toLeviCartan h𝔥 hSplit X)
  rw [Finset.image_sdiff _ _ hr, fullLeviPositiveSystem, Finset.image_image, Finset.image_image]
  have ht := funext (P.normalizerTransport_comp_leviCartanInclusion h𝔥 hSplit hLie hL hM hI n)
  exact congrArg (fun f => (ΦI).image f \ (ΦI).image r) ht.symm

include hM hI in
private theorem leviWeylDifference_isImaginary (n : NL) {α : 𝔥 →ₗ[ℝ] ℂ}
    (hα : α ∈ (ΦI).image (tG (liftN (eN n))) \ ΦI) : R.IsImaginaryCartanRoot 𝔥 α := by
  have hm := (Finset.mem_sdiff.mp hα).1
  rw [image_filter_imaginary_normalizerTransport hI h𝔥 (liftN (eN n))] at hm
  exact (Finset.mem_filter.mp hm).2

include hL hM hI in
/-- The two imaginary signatures count the same changes of positive roots. -/
theorem leviImaginarySignature_eq (hΦ : R.IsCartanPositiveSystem 𝔥 Φ) (n : NL) :
    (L).imaginarySignature B S ((S).image (t n)) =
      (M).imaginarySignature B₀ S₀ ((S₀).image (t₀ (eN n))) := by
  have hS := P.fullLeviPositiveSystem_isCartanPositiveSystem h𝔥 hSplit hLie hΦ
  have hS₀ := P.zeroLeviPositiveSystem_isCartanPositiveSystem hLie h𝔥 hSplit hΦ
  have hr : Function.Injective r := fun _ _ hab => LinearMap.ext fun X =>
    DFunLike.congr_fun hab (P.toLeviCartan h𝔥 hSplit X)
  rw [(P.leviCartan_isElliptic h𝔥 hSplit).imaginarySignature_eq
    (isCartanPositiveSystem_image_normalizerTransport hL hB hS n),
    (P.zeroLeviCartan_isCompactCartan hLie h𝔥 hSplit).isEllipticCartan.imaginarySignature_eq
      (isCartanPositiveSystem_image_normalizerTransport hM hB₀ hS₀ (eN n)),
    P.fullLeviPositiveDifference_eq_image h𝔥 hSplit hLie hL hM hI,
    P.zeroLeviPositiveDifference_eq_image hLie h𝔥 hSplit hM hI,
    Finset.card_image_of_injOn hr.injOn, Finset.card_image_of_injOn (fun α ha β hb he =>
      P.restrictImaginaryRoots_injOn hLie h𝔥 hSplit
        (P.leviWeylDifference_isImaginary h𝔥 hSplit hLie hM hI n ha)
        (P.leviWeylDifference_isImaginary h𝔥 hSplit hLie hM hI n hb) he)]

local notation "E" => P.leviCartanCoverEquiv h𝔥 hSplit hLie Φ

include hL hM hI in
private theorem leviRhoShiftCharacter_eq (n : NL) (b : H) :
    (L).rhoShiftCharacter B S ((S).image (t n)) b =
      (M).rhoShiftCharacter B₀ S₀ ((S₀).image (t₀ (eN n))) (P.leviCartanGroupEquiv h𝔥 hSplit hLie b) := by
  let D := (ΦI).image (tG (liftN (eN n))) \ ΦI
  have hD : D.filter (R.IsImaginaryCartanRoot 𝔥) = D :=
    Finset.filter_eq_self.mpr fun _ => P.leviWeylDifference_isImaginary h𝔥 hSplit hLie hM hI n
  have hprod := P.leviCartanRootCharacter_prod_eq h𝔥 hSplit hLie id D b
  rw [fullLeviPositiveSystem, zeroLeviPositiveSystem, hD] at hprod
  rw [rhoShiftCharacter_apply, rhoShiftCharacter_apply,
    P.fullLeviPositiveDifference_eq_image h𝔥 hSplit hLie hL hM hI,
    P.zeroLeviPositiveDifference_eq_image hLie h𝔥 hSplit hM hI]
  exact hprod

include hL hM hI in
/-- The Levi cover equivalence intertwines the Weyl lifts on the two covers. -/
theorem leviCartanCoverEquiv_rhoCoverWeylHom (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
    (n : NL) (x : (L).rhoCover B S) :
    E (rhoCoverWeylHom hL hB (P.fullLeviPositiveSystem_isCartanPositiveSystem h𝔥 hSplit hLie hΦ) n x) =
      rhoCoverWeylHom hM hB₀ (P.zeroLeviPositiveSystem_isCartanPositiveSystem hLie h𝔥 hSplit hΦ)
        (eN n) (E x) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    simp only [coe_leviCartanCoverEquiv, coe_rhoCoverWeylHom, weylConjHom_apply, coe_cartanConj,
      coe_leviCartanNormalizerEquiv]
    change e ((n : (L).zeroGroup)⁻¹ * (x.val.1 : (L).zeroGroup) * n) =
      (e (n : (L).zeroGroup))⁻¹ * e (x.val.1 : (L).zeroGroup) * e (n : (L).zeroGroup)
    simp only [map_mul, map_inv]
  · simp only [coe_leviCartanCoverEquiv, coe_rhoCoverWeylHom, weylConjHom_apply,
      P.leviRhoShiftCharacter_eq h𝔥 hSplit hLie hL hM hI]

end Langlands.RealReductive.ParabolicPair
