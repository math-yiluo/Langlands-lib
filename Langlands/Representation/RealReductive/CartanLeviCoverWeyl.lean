import Langlands.Representation.RealReductive.CartanLeviNormalizer
import Langlands.Representation.RealReductive.CartanLeviCover
import Langlands.Representation.RealReductive.CartanImaginaryCoverSplit
import Langlands.Representation.RealReductive.CartanImaginaryWeylDenominator
import Langlands.Representation.RealReductive.EllipticRhoCover
import Langlands.Representation.RealReductive.SmoothVectorsLie

/-! # Restriction of the imaginary Weyl lift to the compact Levi -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Classical RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  (hLie : ZeroLeviLieAlgebraStatement.{u, v}) (h𝔥 : R.IsThetaStableCartan 𝔥)
  (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  (hM : P.zeroLevi.IsInnerType) (hI : R.IsInnerType)
  {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}

local notation "𝔟" => P.zeroLeviCartan hLie 𝔥
local notation "ΦI" => Φ.filter (R.IsImaginaryCartanRoot 𝔥)
local notation "Ψ" => P.zeroLeviPositiveSystem hLie h𝔥 hSplit Φ
local notation "r" => fun α : 𝔥 →ₗ[ℝ] ℂ => LinearMap.comp α (P.zeroLeviCartanInclusion hLie h𝔥 hSplit)
local notation "h𝔟" => IsCompactCartan.isThetaStableCartan P.zeroLevi
  (P.zeroLeviCartan_isCompactCartan hLie h𝔥 hSplit)
local notation "NM" => Subgroup.normalizer (P.zeroLevi.cartanSubgroup 𝔟 : Set P.zeroLevi.zeroGroup)
local notation "liftN" => P.zeroLeviCartanNormalizer hLie h𝔥 hSplit hM hI
local notation "transportG" => R.normalizerTransport hI h𝔥
local notation "transportM" => P.zeroLevi.normalizerTransport hM h𝔟

private theorem transported_imaginary (n : NM)
    {α : 𝔥 →ₗ[ℝ] ℂ} (hα : α ∈ (ΦI).image (transportG (liftN n))) :
    R.IsImaginaryCartanRoot 𝔥 α := by
  rw [image_filter_imaginary_normalizerTransport hI h𝔥 (liftN n)] at hα
  exact (Finset.mem_filter.mp hα).2

private theorem image_imaginary_sdiff (s t : Finset (𝔥 →ₗ[ℝ] ℂ))
    (hs : ∀ α ∈ s, R.IsImaginaryCartanRoot 𝔥 α)
    (ht : ∀ α ∈ t, R.IsImaginaryCartanRoot 𝔥 α) :
    (s \ t).image r = s.image r \ t.image r := by
  ext β
  constructor
  · rintro h
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨has, hat⟩ := Finset.mem_sdiff.mp hα
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem r has, ?_⟩
    rintro h
    obtain ⟨γ, hγ, he⟩ := Finset.mem_image.mp h
    exact hat (P.restrictImaginaryRoots_injOn hLie h𝔥 hSplit (ht γ hγ) (hs α has) he ▸ hγ)
  · rintro h
    obtain ⟨hbs, hbt⟩ := Finset.mem_sdiff.mp h
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hbs
    exact Finset.mem_image_of_mem r (Finset.mem_sdiff.mpr
      ⟨hα, fun hat => hbt (Finset.mem_image_of_mem r hat)⟩)

theorem zeroLeviPositiveDifference_eq_image (n : NM) :
    (Ψ).image (transportM n) \ Ψ = ((ΦI).image (transportG (liftN n)) \ ΦI).image r := by
  rw [P.image_imaginary_sdiff hLie h𝔥 hSplit _ _
    (fun _ hα => P.transported_imaginary hLie h𝔥 hSplit hM hI n hα)
    (fun _ hα => (Finset.mem_filter.mp hα).2)]
  unfold zeroLeviPositiveSystem
  rw [Finset.image_image, Finset.image_image]
  congr 2
  funext α
  exact (P.normalizerTransport_comp_zeroLeviCartanInclusion hLie h𝔥 hSplit hM hI n α).symm

private theorem zeroLeviRhoShiftCharacter_eq (n : NM)
    (b : P.zeroLevi.cartanSubgroup 𝔟) (a : R.cartanSubgroup 𝔥) (hab : (b : G) = (a : G)) :
    P.zeroLevi.rhoShiftCharacter 𝔟 Ψ ((Ψ).image (transportM n)) b =
      R.rhoShiftCharacter 𝔥 ΦI ((ΦI).image (transportG (liftN n))) a := by
  have hα (α : 𝔥 →ₗ[ℝ] ℂ) (hα : α ∈ (ΦI).image (transportG (liftN n)) \ ΦI) :
      R.IsImaginaryCartanRoot 𝔥 α :=
    P.transported_imaginary hLie h𝔥 hSplit hM hI n (Finset.mem_sdiff.mp hα).1
  rw [rhoShiftCharacter_apply, rhoShiftCharacter_apply,
    P.zeroLeviPositiveDifference_eq_image hLie h𝔥 hSplit hM hI n,
    Finset.prod_image (fun α ha β hb e =>
      P.restrictImaginaryRoots_injOn hLie h𝔥 hSplit (hα α ha) (hα β hb) e)]
  exact Finset.prod_congr rfl fun α hm =>
    P.zeroLeviCartanRootCharacter_eq hLie h𝔥 hSplit (hα α hm) b a hab

/-- The imaginary signature of a lifted normalizer element is the compact
Levi signature. Both count the same changes of positive imaginary roots. -/
theorem zeroLeviImaginarySignature_eq (hΦ : R.IsCartanPositiveSystem 𝔥 Φ) (n : NM) :
    P.zeroLevi.imaginarySignature 𝔟 Ψ ((Ψ).image (transportM n)) =
      R.imaginarySignature 𝔥 ΦI ((ΦI).image (transportG (liftN n))) := by
  have hΨ := P.zeroLeviPositiveSystem_isCartanPositiveSystem hLie h𝔥 hSplit hΦ
  have hEll := (P.zeroLeviCartan_isCompactCartan hLie h𝔥 hSplit).isEllipticCartan
  have hα (α : 𝔥 →ₗ[ℝ] ℂ) (hα : α ∈ (ΦI).image (transportG (liftN n)) \ ΦI) :
      R.IsImaginaryCartanRoot 𝔥 α :=
    P.transported_imaginary hLie h𝔥 hSplit hM hI n (Finset.mem_sdiff.mp hα).1
  rw [hEll.imaginarySignature_eq (isCartanPositiveSystem_image_normalizerTransport hM h𝔟 hΨ n),
    P.zeroLeviPositiveDifference_eq_image hLie h𝔥 hSplit hM hI n,
    Finset.card_image_of_injOn (fun α ha β hb e =>
      P.restrictImaginaryRoots_injOn hLie h𝔥 hSplit (hα α ha) (hα β hb) e),
    imaginarySignature, Finset.filter_eq_self.mpr hα]

/-- The lift on the compact Levi cover agrees with the ambient imaginary lift
under the compact-cover identification. -/
theorem imaginaryRhoCoverWeylHom_zeroLeviCartanRhoCover (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
    (e : P.zeroLevi.rhoCover 𝔟 Ψ ≃ₜ* R.rhoCoverCompactPart 𝔥 ΦI)
    (he : ∀ x : P.zeroLevi.rhoCover 𝔟 Ψ,
      (x.val.1 : G) = ((e x : R.rhoCover 𝔥 ΦI).val.1 : G) ∧
      x.val.2 = (e x : R.rhoCover 𝔥 ΦI).val.2)
    (n : NM) (x : P.zeroLevi.rhoCover 𝔟 Ψ) :
    imaginaryRhoCoverWeylHom hI h𝔥 (liftN n) hΦ (e x : R.rhoCover 𝔥 ΦI) =
      (e (rhoCoverWeylHom hM h𝔟 (P.zeroLeviPositiveSystem_isCartanPositiveSystem hLie h𝔥 hSplit hΦ)
        n x) : R.rhoCover 𝔥 ΦI) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    rw [← (he _).1]
    simp only [coe_imaginaryRhoCoverWeylHom, coe_rhoCoverWeylHom, weylConjHom_apply,
      coe_cartanConj, Subgroup.coe_mul, Subgroup.coe_inv, coe_zeroLeviCartanNormalizer, (he x).1]
  · rw [← (he _).2]
    have hShift := P.zeroLeviRhoShiftCharacter_eq hLie h𝔥 hSplit hM hI (Φ := Φ) n x.val.1
      (e x : R.rhoCover 𝔥 ΦI).val.1 (he x).1
    simp only [coe_imaginaryRhoCoverWeylHom, coe_rhoCoverWeylHom, weylConjHom_apply,
      hShift, (he x).2]

/-- A lifted compact Levi normalizer element fixes each split exponential on
the imaginary cover. -/
theorem imaginaryRhoCoverWeylHom_rhoCoverExp_split (hR : R.IsConnectedRealPoints)
    (hΦ : R.IsCartanPositiveSystem 𝔥 Φ) (n : NM) (Y : R.cartanZeroLieAlgebra 𝔥)
    (hY : (R.cartanZeroToCartan 𝔥 Y : R.lieAlgebra) ∈ R.pSpace) :
    let hRoots : ∀ α ∈ ΦI, R.IsCartanRoot 𝔥 α := fun _ hα => (Finset.mem_filter.mp hα).2.1
    imaginaryRhoCoverWeylHom hI h𝔥 (liftN n) hΦ (rhoCoverExpOfRoots hR h𝔥 hRoots Y) =
      rhoCoverExpOfRoots hR h𝔥 hRoots Y := by
  intro hRoots
  let s := rhoCoverExpOfRoots hR h𝔥 hRoots Y
  have hm : (n : G)⁻¹ ∈ P.leviSubgroup :=
    P.leviSubgroup.inv_mem ((n : P.zeroLeviSubgroup).property).1
  have hFix : R.adjoint (n : G)⁻¹ (R.cartanZeroToCartan 𝔥 Y : R.lieAlgebra) =
      (R.cartanZeroToCartan 𝔥 Y : R.lieAlgebra) :=
    P.adjoint_eq_of_cartan_split hSplit ⟨(n : G)⁻¹, hm⟩ _ hY
  change imaginaryRhoCoverWeylHom hI h𝔥 (liftN n) hΦ s = s
  apply Subtype.ext
  rw [coe_imaginaryRhoCoverWeylHom, weylConjHom_apply]
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    simp only [coe_cartanConj, Subgroup.coe_mul, Subgroup.coe_inv, coe_zeroLeviCartanNormalizer]
    rw [coe_rhoCoverExpOfRoots_base hR h𝔥 hRoots Y]
    simpa only [inv_inv, hFix] using
      (R.exp_adjoint_apply (n : G)⁻¹ (R.cartanZeroToCartan 𝔥 Y : R.lieAlgebra)).symm
  · change s.val.2 * R.rhoShiftCharacter 𝔥 ΦI ((ΦI).image (transportG (liftN n))) s.val.1 = s.val.2
    rw [rhoShiftCharacter_apply, Finset.prod_eq_one, mul_one]
    intro α hα
    exact cartanRootCharacter_rhoCoverExp_base_eq_one_of_imaginary hR h𝔥 hRoots
      (P.transported_imaginary hLie h𝔥 hSplit hM hI n (Finset.mem_sdiff.mp hα).1) Y hY

end Langlands.RealReductive.ParabolicPair
