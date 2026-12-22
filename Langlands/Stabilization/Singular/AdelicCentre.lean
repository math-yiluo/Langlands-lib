import Langlands.Stabilization.Singular.FixedTransporter
import Mathlib.GroupTheory.Subgroup.Center

/-! # The nonabelian coefficients for the adelic obstruction -/

noncomputable section

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry GroupScheme Global Elliptic Endoscopy Endoscopy.LocalDuality
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F] (I : GroupScheme (Spec (CommRingCat.of F)))

local notation "Ω" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "act" => TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F) I

/-- Geometric points embedded diagonally which commute with all geometric adelic points. -/
def diagonalCentre : Subgroup (OverAdeles F I) :=
  (geometricDiagonal F I).range ⊓ Subgroup.center _

instance diagonalCentreNormal : (diagonalCentre F I).Normal :=
  Subgroup.normal_of_le_center inf_le_right

/-- Coefficients for the class of the transporter torsor. -/
abbrev AdelicCentreQuotient := OverAdeles F I ⧸ diagonalCentre F I

/-- Project geometric adelic points modulo the diagonal centre. -/
def centreProjection : OverAdeles F I →* AdelicCentreQuotient F I :=
  QuotientGroup.mk' (diagonalCentre F I)

theorem conjugate_diagonal (σ : Γ) (x : Lie.AffinePoints I Ω) :
    act σ (geometricDiagonal F I x) = geometricDiagonal F I (Lie.affineMap I σ.toAlgHom x) := by
  unfold geometricDiagonal TensorGaloisPoint.conjugate
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp]
  congr 1

/-- Galois action on the central quotient by conjugating the first tensor factor. -/
def conjugateCentreQuotient (σ : Γ) : AdelicCentreQuotient F I →* AdelicCentreQuotient F I :=
  QuotientGroup.map _ _ (act σ) (by
    rintro _ ⟨⟨x, rfl⟩, hx⟩
    refine ⟨⟨_, (conjugate_diagonal F I σ x).symm⟩, Subgroup.mem_center_iff.mpr ?_⟩
    intro y
    have h := congrArg (act σ) (Subgroup.mem_center_iff.mp hx (act σ⁻¹ y))
    rw [map_mul, map_mul, ← TensorGaloisPoint.conjugate_mul, mul_inv_cancel,
      TensorGaloisPoint.conjugate_one] at h
    exact h)

instance centreQuotientAction : MulDistribMulAction Γ (AdelicCentreQuotient F I) where
  smul σ x := conjugateCentreQuotient F I σ x
  one_smul x := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (diagonalCentre F I) x
    exact congrArg (centreProjection F I) (TensorGaloisPoint.conjugate_one F Ω (Adeles F) I y)
  mul_smul σ τ x := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (diagonalCentre F I) x
    exact congrArg (centreProjection F I) (TensorGaloisPoint.conjugate_mul F Ω (Adeles F) I σ τ y)
  smul_one σ := map_one (conjugateCentreQuotient F I σ)
  smul_mul σ x y := map_mul (conjugateCentreQuotient F I σ) x y

theorem smul_centreProjection (σ : Γ) (x : OverAdeles F I) :
    σ • centreProjection F I x = centreProjection F I (act σ x) := rfl

/-- Diagonal subgroup in the central quotient. -/
def diagonalImage : Subgroup (AdelicCentreQuotient F I) :=
  (geometricDiagonal F I).range.map (centreProjection F I)

instance diagonalImageAction : MulDistribMulAction Γ (diagonalImage F I) where
  smul σ x := ⟨σ • x.val, by
    obtain ⟨v, ⟨w, rfl⟩, hw⟩ := x.property
    rw [← hw, smul_centreProjection, conjugate_diagonal]
    exact ⟨_, ⟨_, rfl⟩, rfl⟩⟩
  one_smul x := Subtype.ext (one_smul Γ x.val)
  mul_smul σ τ x := Subtype.ext (mul_smul σ τ x.val)
  smul_one σ := Subtype.ext (smul_one σ)
  smul_mul σ x y := Subtype.ext (smul_mul' σ x.val y.val)

/-- Nonabelian continuous first cohomology of the adelic central quotient. -/
abbrev AdelicCentreH1 := StableOrbit.LocallyConstantH1 Γ (AdelicCentreQuotient F I)

/-- The diagonal map in continuous first cohomology in Theorem 2.2. -/
def diagonalH1 : StableOrbit.LocallyConstantH1 Γ (diagonalImage F I) → AdelicCentreH1 F I :=
  mapContinuousH1 (diagonalImage F I).subtype (fun _ _ => rfl)

end Langlands.Stabilization.Singular
