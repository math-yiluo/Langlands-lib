import Langlands.BaseChange.Norm
import Langlands.Group.GL.Maps
import Langlands.Shimura.Unitary.KottwitzDualGroup

/-!
# The signed twist of the general linear group

The matrix action of AGIKMS §1.4 combines the pinned inverse transpose
with the coefficient involution (identity when the fields coincide).
-/

noncomputable section

namespace Langlands.Endoscopy
open BaseChange Shimura.KottwitzDual

universe u v
variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
  (σ : E ≃ₐ[F] E) (n : ℕ)

theorem entrywiseAut_signedAntidiagonal :
    entrywiseAut σ n (signedAntidiagonalUnit n E) = signedAntidiagonalUnit n E := by
  ext i j
  rw [entrywiseAut_apply_apply]
  change σ (signedAntidiagonal n E i j) = signedAntidiagonal n E i j
  simp [signedAntidiagonal, apply_ite σ]

theorem entrywiseAut_twist (g : GeneralLinear n E) :
    entrywiseAut σ n (twist n E g) = twist n E (entrywiseAut σ n g) := by
  rw [twist_apply, twist_apply, map_mul, map_mul, map_inv, entrywiseAut_signedAntidiagonal]
  congr 2

variable (hσ : σ * σ = 1)

include hσ in
theorem glTwist_involutive :
    Function.Involutive (fun g : GeneralLinear n E => twist n E (entrywiseAut σ n g)) := by
  intro g
  dsimp only
  rw [entrywiseAut_twist, twist_twist, ← entrywiseAut_mul_apply, hσ, entrywiseAut_one_apply]

/-- The pinned conjugate inverse transpose, with the same formula for its inverse. -/
def glTwist (hσ : σ * σ = 1) : GeneralLinear n E ≃* GeneralLinear n E where
  toFun g := twist n E (entrywiseAut σ n g)
  invFun g := twist n E (entrywiseAut σ n g)
  left_inv := glTwist_involutive σ n hσ
  right_inv := glTwist_involutive σ n hσ
  map_mul' g k := by rw [map_mul, map_mul]

theorem glTwist_apply (g : GeneralLinear n E) :
    glTwist σ n hσ g = signedAntidiagonalUnit n E *
      GeneralLinear.inverseTranspose n E (entrywiseAut σ n g) * (signedAntidiagonalUnit n E)⁻¹ :=
  rfl

@[simp] theorem glTwist_glTwist (g : GeneralLinear n E) :
    glTwist σ n hσ (glTwist σ n hσ g) = g := glTwist_involutive σ n hσ g

@[simp] theorem glTwist_one (g : GeneralLinear n E) :
    glTwist (1 : E ≃ₐ[F] E) n (one_mul _) g = twist n E g := by
  change twist n E (entrywiseAut (1 : E ≃ₐ[F] E) n g) = _
  rw [entrywiseAut_one_apply]

variable [TopologicalSpace E] [IsTopologicalRing E]

include hσ in
theorem continuous_glTwist (hc : Continuous σ) : Continuous (glTwist σ n hσ) := by
  have he : Continuous (entrywiseAut σ n) := hc.generalLinearGroup_map
  simp only [show (glTwist σ n hσ : GeneralLinear n E → GeneralLinear n E) = _ from
    funext (glTwist_apply σ n hσ)]
  exact (continuous_const.mul ((GeneralLinear.continuous_inverseTranspose n E).comp he)).mul
    continuous_const

/-- Continuous version for transport of induced representations. -/
def glTwistContinuous (hσ : σ * σ = 1) (hc : Continuous σ) :
    GeneralLinear n E ≃ₜ* GeneralLinear n E where
  toMulEquiv := glTwist σ n hσ
  continuous_toFun := continuous_glTwist σ n hσ hc
  continuous_invFun := continuous_glTwist σ n hσ hc

end Langlands.Endoscopy
