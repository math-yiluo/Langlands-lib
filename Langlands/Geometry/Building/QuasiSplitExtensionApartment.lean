import Langlands.Geometry.Building.QuasiSplitExtensionDirection

/-! # The pinning-based affine map of scalar-extended apartments -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building.QuasiSplitExtensionTorus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {S T : CommGroupScheme (Spec (CommRingCat.of k))}
  {i : S.toGrp ⟶ G} [Mono i.hom.hom.left] {t : T.toGrp ⟶ G}
  (A : QuasiSplitExtensionTorus (ℓ := ℓ) (i := i) t)

local instance : Mono A.ambientInclusion.hom.hom.left :=
  mono_of_isMaximalSplitTorus A.isMaximal

variable {ω : kˣ → ℝ} {ν : ℓˣ → ℝ}
  {D : KPApartmentData i ω} {E : KPApartmentData A.ambientInclusion ν}
  (hS : IsSplitTorus S.toGrp) (e : ℕ) (o : D.Apartment) (oℓ : E.Apartment)

/-- The affine scalar-extension map with prescribed origins. For the common valuation
use `e = 1`, and for separate integer normalizations use the ramification index. -/
def apartmentExtension : D.Apartment →ᵃ[ℝ] E.Apartment where
  toFun x := ((e : ℝ) • A.reducedDirection hS (x -ᵥ o)) +ᵥ oℓ
  linear := (e : ℝ) • A.reducedDirection hS
  map_vadd' x w := by
    change ((e : ℝ) • A.reducedDirection hS ((w +ᵥ x) -ᵥ o)) +ᵥ oℓ =
      ((e : ℝ) • A.reducedDirection hS w) +ᵥ (((e : ℝ) • A.reducedDirection hS (x -ᵥ o)) +ᵥ oℓ)
    rw [vadd_vsub_assoc, map_add, smul_add, add_vadd]

@[simp]
theorem apartmentExtension_origin : A.apartmentExtension hS e o oℓ o = oℓ := by
  change ((e : ℝ) • A.reducedDirection hS (o -ᵥ o)) +ᵥ oℓ = oℓ
  rw [vsub_self, map_zero, smul_zero, zero_vadd]

/-- The affine difference is the unscaled reduced direction multiplied by `e`. -/
theorem apartmentExtension_vsub (x y : D.Apartment) :
    A.apartmentExtension hS e o oℓ x -ᵥ A.apartmentExtension hS e o oℓ y =
      (e : ℝ) • A.reducedDirection hS (x -ᵥ y) :=
  ((A.apartmentExtension hS e o oℓ).linear_apply_vsub x y).symm

/-- On real cocharacter representatives the affine difference is the base-changed
cocharacter inclusion with the normalization factor. -/
theorem apartmentExtension_mk_vadd (x : D.Apartment) (w : V S) :
    A.apartmentExtension hS e o oℓ ((rootAnnihilator i).mkQ w +ᵥ x) =
      (rootAnnihilator A.ambientInclusion).mkQ ((e : ℝ) • A.direction hS w) +ᵥ
        A.apartmentExtension hS e o oℓ x := by
  rw [AffineMap.map_vadd]
  change ((e : ℝ) • A.reducedDirection hS ((rootAnnihilator i).mkQ w)) +ᵥ _ = _
  rw [A.reducedDirection_mk, map_smul]

/-- Positive valuation normalization and injectivity of the reduced direction give an
injection of apartments. -/
theorem apartmentExtension_injective (he : 0 < e) :
    Function.Injective (A.apartmentExtension hS e o oℓ) := by
  intro x y heq
  have hzero := A.apartmentExtension_vsub hS e o oℓ x y
  rw [heq, vsub_self] at hzero
  have he' : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  have hdir : A.reducedDirection hS (x -ᵥ y) = 0 := by
    calc
      _ = (e : ℝ)⁻¹ • ((e : ℝ) • A.reducedDirection hS (x -ᵥ y)) := by
        rw [smul_smul, inv_mul_cancel₀ he', one_smul]
      _ = 0 := by rw [← hzero, smul_zero]
  have hv : x -ᵥ y = 0 := A.reducedDirection_injective hS (by rw [hdir, map_zero])
  exact vsub_eq_zero_iff_eq.mp hv

/-- The direction and the single prescribed value at the source origin determine the map. -/
theorem apartmentExtension_unique (f : D.Apartment →ᵃ[ℝ] E.Apartment)
    (hlin : f.linear = (e : ℝ) • A.reducedDirection hS) (ho : f o = oℓ) :
    f = A.apartmentExtension hS e o oℓ := by
  ext x
  nth_rw 1 [← vsub_vadd x o]
  rw [AffineMap.map_vadd, hlin, ho]
  rfl

/-- Changing origins preserves the map exactly when the two shifts are related by its
reduced direction. -/
theorem apartmentExtension_changeOrigin_iff (o' : D.Apartment) (oℓ' : E.Apartment) :
    A.apartmentExtension hS e o oℓ = A.apartmentExtension hS e o' oℓ' ↔
      oℓ' -ᵥ oℓ = (e : ℝ) • A.reducedDirection hS (o' -ᵥ o) := by
  constructor
  · intro h
    have horigin := A.apartmentExtension_origin hS e o' oℓ'
    rw [← h] at horigin
    calc
      oℓ' -ᵥ oℓ =
          A.apartmentExtension hS e o oℓ o' -ᵥ A.apartmentExtension hS e o oℓ o :=
        congrArg₂ (· -ᵥ ·) horigin.symm (A.apartmentExtension_origin hS e o oℓ).symm
      _ = _ := A.apartmentExtension_vsub hS e o oℓ o' o
  · intro h
    apply A.apartmentExtension_unique hS e o' oℓ' _ rfl
    have horigin := A.apartmentExtension_vsub hS e o oℓ o' o
    rw [A.apartmentExtension_origin, ← h] at horigin
    exact (vsub_left_injective (p := oℓ)) horigin

end Langlands.Geometry.Building.QuasiSplitExtensionTorus
