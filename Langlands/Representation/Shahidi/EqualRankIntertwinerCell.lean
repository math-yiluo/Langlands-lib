import Batteries.Tactic.OpenPrivate
import Langlands.Representation.Shahidi.EqualBlockCell
import Langlands.Group.GL.ParabolicQuotient

/-! # The equal-rank intertwiner on the lower open cell -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear Matrix

universe u

variable {R : Type u} [CommRing R] {r : ℕ}

open private equalBlockCoordinates equalBlockCoordinates_injective equalBlockCoordinates_upper
  equalBlockCoordinates_lower equalBlockCoordinates_blockSum equalBlockCoordinates_blockWeyl
  from Langlands.Representation.Shahidi.EqualBlockCell

private theorem scalar_neg_one_val :
    (GeneralLinear.scalar (n := r) (-1 : Rˣ)).val = (-1 : Matrix (Fin r) (Fin r) R) := by
  change Matrix.diagonal (fun _ => (-1 : R)) = _
  ext i j
  by_cases h : i = j <;> simp [h]

private theorem blockWeyl_mul_upper_mul_lower (g : GeneralLinear r R)
    (Y : Matrix (Fin r) (Fin r) R) :
    blockWeyl r r R * upper r r R g.val * lower r r R Y =
      upper r r R (g⁻¹).val * blockSum (GeneralLinear.scalar (-1 : Rˣ) * g⁻¹, g) *
        lower r r R (Y + (g⁻¹).val) := by
  apply equalBlockCoordinates_injective
  have hscalar : (GeneralLinear.scalar (-1 : Rˣ) * g⁻¹).val = -(g⁻¹).val := by
    rw [Units.val_mul, scalar_neg_one_val, neg_mul, one_mul]
  simp [map_mul, equalBlockCoordinates_blockWeyl, equalBlockCoordinates_upper,
    equalBlockCoordinates_lower, equalBlockCoordinates_blockSum, fromBlocks_multiply,
    hscalar, Matrix.mul_add, add_comm]

variable (hr : 0 < r)

local notation "D" => twoBlocks r r hr hr
local notation "e" => twoBlockLeviEquiv hr hr R

private def upperInParabolic (X : Matrix (Fin r) (Fin r) R) : (D).parabolic R :=
  ⟨upper r r R X, (D).unipotentSubgroup_le_parabolic R (upper_mem_twoBlocks_unipotent hr X)⟩

private theorem leviProjection_upperInParabolic (X : Matrix (Fin r) (Fin r) R) :
    (D).leviProjection R (upperInParabolic hr X) = 1 := by
  obtain ⟨u, hu, he⟩ := upper_mem_twoBlocks_unipotent hr X
  have hx : u = upperInParabolic hr X := Subtype.ext he
  rw [← hx]
  exact hu

/-- The parabolic factor in the equal-rank exchange of an invertible
integration coordinate followed by a lower radical element. -/
def equalRankExchangeParabolic (g : GeneralLinear r R) : (D).parabolic R :=
  upperInParabolic hr (g⁻¹).val *
    (D).leviInParabolic R ((e).symm (GeneralLinear.scalar (-1 : Rˣ) * g⁻¹, g))

theorem equalRankExchangeParabolic_levi (g : GeneralLinear r R) :
    (e) ((D).leviProjection R (equalRankExchangeParabolic hr g)) =
      (GeneralLinear.scalar (-1 : Rˣ) * g⁻¹, g) := by
  rw [equalRankExchangeParabolic, map_mul, leviProjection_upperInParabolic, one_mul,
    BlockShape.leviProjection_section, MulEquiv.apply_symm_apply]

private theorem equalRankExchangeParabolic_val (g : GeneralLinear r R) :
    (equalRankExchangeParabolic hr g).val =
      upper r r R (g⁻¹).val * blockSum (GeneralLinear.scalar (-1 : Rˣ) * g⁻¹, g) := by
  simp only [equalRankExchangeParabolic, Subgroup.coe_mul, BlockShape.leviInParabolic_val,
    twoBlocks_leviEmbedding, twoBlockLeviEquiv_symm_first, twoBlockLeviEquiv_symm_second]
  rfl

/-- For an invertible coordinate the unsigned exchange sends a lower
coordinate `Y` to `Y + g⁻¹`, with the displayed parabolic factor. -/
theorem equalRankExchange_mul_lower (g : GeneralLinear r R) (Y : Matrix (Fin r) (Fin r) R) :
    blockWeyl r r R * upper r r R g.val * lower r r R Y =
      (equalRankExchangeParabolic hr g).val * lower r r R (Y + (g⁻¹).val) := by
  rw [equalRankExchangeParabolic_val]
  exact blockWeyl_mul_upper_mul_lower g Y

/-- Membership after the exchange in the lower open cell forces the
integration coordinate to be invertible. -/
theorem exists_gl_of_equalRankExchange_mul_lower {X Y Z : Matrix (Fin r) (Fin r) R}
    (p : (D).parabolic R)
    (h : blockWeyl r r R * upper r r R X * lower r r R Y = p.val * lower r r R Z) :
    ∃ g : GeneralLinear r R, g.val = X := by
  let d := (D).leviInParabolic R ((e).symm (GeneralLinear.scalar (-1 : Rˣ), 1))
  have hd : d.val = blockSum (GeneralLinear.scalar (-1 : Rˣ), (1 : GeneralLinear r R)) := by
    simp only [d, BlockShape.leviInParabolic_val, twoBlocks_leviEmbedding,
      twoBlockLeviEquiv_symm_first, twoBlockLeviEquiv_symm_second]
    rfl
  refine exists_gl_of_signedBlockWeyl_mul_upper_eq_parabolic_mul_lower hr X (Z - Y) (d * p) ?_
  calc
    signedBlockWeyl r R * upper r r R X =
        d.val * (blockWeyl r r R * upper r r R X * lower r r R Y) * (lower r r R Y)⁻¹ := by
      rw [signedBlockWeyl_eq_sign_mul_blockWeyl, ← hd, ← mul_assoc d.val, mul_inv_cancel_right]
      simp only [mul_assoc]
    _ = (d * p).val * lower r r R (Z - Y) := by
      rw [h, sub_eq_add_neg, lower_add, lower_neg]
      simp only [Subgroup.coe_mul, mul_assoc]

end Langlands.Shahidi
