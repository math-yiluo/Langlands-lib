import Langlands.Representation.RealReductive.EllipticCartanCentralProduct
import Langlands.Representation.RealReductive.RhoCoverCharacterDescent
import Langlands.Representation.RealReductive.ZeroGroupCentre
import Mathlib.GroupTheory.NoncommCoprod

/-! # Central extension of genuine characters of the elliptic ρ-cover -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)}

local notation "B" => R.cartanSubgroup 𝔥
local notation "Btilde" => R.rhoCover 𝔥 P
local notation "ZB" => R.cartanCentralSubgroup 𝔥
local notation "proj" => R.rhoCoverProjection 𝔥 P

theorem cartanRootCharacter_eq_one_of_mem_cartanCentralSubgroup (hI : R.IsInnerType)
    (α : 𝔥 →ₗ[ℝ] ℂ) (z : ZB) : R.cartanRootCharacter 𝔥 α z.1 = 1 := by
  have hz := R.mem_center_of_mem_center_zeroGroup hI z.2
  have hAd : R.adjointLie ((z.1 : R.zeroGroup) : G) = 1 :=
    LieEquiv.ext (R.adjoint_eq_self_of_mem_center hz)
  have hComplex : R.complexAdjoint ((z.1 : R.zeroGroup) : G) = 1 := by
    change lieEquivBaseChangeHom ℂ (R.adjointLie ((z.1 : R.zeroGroup) : G)) = 1
    rw [hAd, map_one]
  have hAction : R.cartanRootAction 𝔥 α z.1 = 1 := by
    ext x
    change R.complexAdjoint ((z.1 : R.zeroGroup) : G) x.1 = x.1
    rw [hComplex]
    rfl
  apply Units.ext
  change LinearMap.det (R.cartanRootAction 𝔥 α z.1) = 1
  rw [hAction]
  exact LinearMap.det_id

theorem rhoSquareCharacter_eq_one_of_mem_cartanCentralSubgroup (hI : R.IsInnerType) (z : ZB) :
    R.rhoSquareCharacter 𝔥 P z.1 = 1 := by
  rw [rhoSquareCharacter, MonoidHom.finsetProd_apply]
  exact Finset.prod_eq_one fun α _ => cartanRootCharacter_eq_one_of_mem_cartanCentralSubgroup hI α z

/-- A central Cartan element lifts to the ρ-cover with second coordinate one. -/
def rhoCoverCentralLift (hI : R.IsInnerType) (P : Finset (𝔥 →ₗ[ℝ] ℂ)) :
    ZB →* R.rhoCover 𝔥 P :=
  ((MonoidHom.prod (ZB).subtype (1 : ZB →* ℂˣ))).codRestrict _ fun z =>
    (R.mem_rhoCover 𝔥).mpr (by
      change (1 : ℂˣ) ^ 2 = R.rhoSquareCharacter 𝔥 P z.1
      rw [one_pow, rhoSquareCharacter_eq_one_of_mem_cartanCentralSubgroup hI z])

@[simp]
theorem coe_rhoCoverCentralLift (hI : R.IsInnerType) (z : ZB) :
    ((rhoCoverCentralLift hI P z : Btilde) : B × ℂˣ) = (z.1, 1) := rfl

/-- The part of the ρ-cover above the Cartan elements in the identity component of `⁰G`. -/
def rhoCoverOnIdentityComponent (R : RealReductiveGroup A G) (𝔥 : LieSubalgebra ℝ R.lieAlgebra)
    (P : Finset (𝔥 →ₗ[ℝ] ℂ)) : Subgroup (R.rhoCover 𝔥 P) :=
  (Subgroup.connectedComponentOfOne R.zeroGroup).comap
    ((R.cartanSubgroup 𝔥).subtype.comp (R.rhoCoverProjection 𝔥 P))

local notation "Btilde₀" => rhoCoverOnIdentityComponent R 𝔥 P

theorem isOpen_rhoCoverOnIdentityComponent (hI : R.IsInnerType) :
    IsOpen (Btilde₀ : Set Btilde) := by
  exact (R.zeroReductive hI).isOpen_connectedComponentOfOne.preimage
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))

/-- Multiplication of the central lifts and the ρ-cover over the identity component. -/
def rhoCoverCentralMultiplication (hI : R.IsInnerType) : ZB × Btilde₀ →* Btilde :=
  (rhoCoverCentralLift hI P).noncommCoprod (Btilde₀).subtype fun z x => by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact (Subgroup.mem_center_iff.mp z.2 ((proj x.1 : B) : R.zeroGroup)).symm
    · exact (one_mul _).trans (mul_one _).symm

@[simp]
theorem rhoCoverCentralMultiplication_apply (hI : R.IsInnerType) (z : ZB) (y : Btilde₀) :
    rhoCoverCentralMultiplication hI (z, y) = rhoCoverCentralLift hI P z * y.1 := rfl

theorem rhoCoverCentralMultiplication_surjective (hconn : R.IsConnectedRealPoints)
    (hI : R.IsInnerType) (hh : R.IsEllipticCartan 𝔥) :
    Function.Surjective (rhoCoverCentralMultiplication (P := P) hI) := by
  intro x
  obtain ⟨z, hz, c, hc, hzc⟩ := exists_center_mul_of_mem_ellipticCartan hconn hI hh (proj x)
  let lift := rhoCoverCentralLift hI P ⟨z, hz⟩
  have hproj : proj (lift⁻¹ * x) = c := by
    rw [map_mul, map_inv, show proj lift = z from rfl, ← hzc, inv_mul_cancel_left]
  have hy : lift⁻¹ * x ∈ Btilde₀ := by
    change ((proj (lift⁻¹ * x) : B) : R.zeroGroup) ∈ Subgroup.connectedComponentOfOne R.zeroGroup
    rw [hproj]
    exact (continuous_subtype_val.mapsTo_connectedComponent (1 : B)) hc
  exact ⟨(⟨z, hz⟩, ⟨lift⁻¹ * x, hy⟩), mul_inv_cancel_left lift x⟩

/-- Compatible characters of the central lifts and the open part of the ρ-cover extend to a
continuous character of the whole cover. -/
theorem exists_rhoCoverCharacter_of_centralProduct (hconn : R.IsConnectedRealPoints)
    (hI : R.IsInnerType) (hh : R.IsEllipticCartan 𝔥) (χ : ZB →* ℂˣ) (η : Btilde₀ →* ℂˣ)
    (hη : Continuous η)
    (hagrees : ∀ (z : ZB) (hz : rhoCoverCentralLift hI P z ∈ Btilde₀),
      η ⟨rhoCoverCentralLift hI P z, hz⟩ = χ z) :
    ∃ η' : Btilde →* ℂˣ, Continuous η' ∧
      η'.comp (rhoCoverCentralLift hI P) = χ ∧ η'.comp (Btilde₀).subtype = η := by
  let mult := rhoCoverCentralMultiplication (P := P) hI
  let prodChar := χ.coprod η
  have hk : mult.ker ≤ prodChar.ker := by
    rintro ⟨z, x⟩ hx
    have he : rhoCoverCentralLift hI P z * x.1 = 1 := MonoidHom.mem_ker.mp hx
    have hLift : rhoCoverCentralLift hI P z = x.1⁻¹ := eq_inv_of_mul_eq_one_left he
    have hz : rhoCoverCentralLift hI P z ∈ Btilde₀ := hLift.symm ▸ (Btilde₀).inv_mem x.2
    have hEq : (⟨rhoCoverCentralLift hI P z, hz⟩ : Btilde₀) = x⁻¹ := Subtype.ext hLift
    have hχ := hagrees z hz
    rw [hEq, map_inv] at hχ
    exact MonoidHom.mem_ker.mpr (by change χ z * η x = 1; rw [← hχ, inv_mul_cancel])
  let hs := rhoCoverCentralMultiplication_surjective (P := P) hconn hI hh
  let η' := mult.liftOfSurjective hs ⟨prodChar, hk⟩
  have he (z : ZB) (x : Btilde₀) : η' (mult (z, x)) = χ z * η x :=
    mult.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hs) _ (z, x)
  have hz : η'.comp (rhoCoverCentralLift hI P) = χ := by
    apply MonoidHom.ext
    intro z
    simpa [mult] using he z 1
  have hx : η'.comp (Btilde₀).subtype = η := by
    apply MonoidHom.ext
    intro x
    simpa [mult] using he 1 x
  refine ⟨η', continuous_of_continuousAt_one η' ?_, hz, hx⟩
  have hopen := (isOpen_rhoCoverOnIdentityComponent (P := P) (𝔥 := 𝔥) hI).isOpenEmbedding_subtypeVal
  have hsmall : ContinuousAt (η' ∘ Subtype.val) (1 : Btilde₀) := by
    change ContinuousAt (η'.comp (Btilde₀).subtype) (1 : Btilde₀)
    rw [hx]
    exact hη.continuousAt
  exact hopen.continuousAt_iff.mp hsmall

/-- The nonidentity element of the kernel of the ρ-cover projection. -/
def rhoCoverSign (R : RealReductiveGroup A G) (𝔥 : LieSubalgebra ℝ R.lieAlgebra)
    (P : Finset (𝔥 →ₗ[ℝ] ℂ)) : R.rhoCover 𝔥 P :=
  ⟨(1, -1), (R.mem_rhoCover 𝔥).mpr (by simp)⟩

theorem rhoCoverSign_mem_rhoCoverOnIdentityComponent :
    rhoCoverSign R 𝔥 P ∈ Btilde₀ := (Subgroup.connectedComponentOfOne R.zeroGroup).one_mem

theorem isGenuineRhoCoverCharacter_iff_apply_sign (η : Btilde →* ℂˣ) :
    R.IsGenuineRhoCoverCharacter 𝔥 P η ↔ Continuous η ∧ η (rhoCoverSign R 𝔥 P) = -1 := by
  constructor
  · intro h
    exact ⟨h.1, by simpa only [map_one] using h.2 1 (rhoCoverSign R 𝔥 P) rfl rfl⟩
  · rintro ⟨hc, hsign⟩
    refine ⟨hc, fun x y h₁ h₂ => ?_⟩
    have h : y = rhoCoverSign R 𝔥 P * x := by
      apply Subtype.ext
      apply Prod.ext
      · exact h₁.trans (one_mul _).symm
      · exact h₂.trans (neg_one_mul _).symm
    rw [h, map_mul, hsign, neg_one_mul]

end Langlands.RealReductive.RealReductiveGroup
