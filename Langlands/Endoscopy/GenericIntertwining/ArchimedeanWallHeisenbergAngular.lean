import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergCenter
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAngularParameter
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRadialCharacter
import Langlands.LocalFactor.ComplexCharacterExistence

/-! # The angular inducing character of a multipliable unitary weight -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned MatrixWeight OppositeRoot ClassicalAdjoint
open ArchimedeanClassical (component complexAngular realAngular realAngular_ofComplex
  complexAngular_unit complexAngular_positive)
open Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean
open scoped _root_.Matrix Classical

variable {n : ℕ} {L : Levi .linear n} {β : Weight n}
  (φ : ClassicalAdjoint.Parameter L .unitary component)

namespace ClassicalAdjoint.Parameter

/-- Keep the angular part of a unitary twisted parameter on the real Weil group. -/
def unitaryAngular : Parameter L .unitary component :=
  φ.reindexWeil realAngular (fun _ => rfl)

theorem unitaryAngular_bounded (hφ : φ.Bounded) : φ.unitaryAngular.Bounded :=
  hφ.reindexWeil realAngular (fun _ => rfl)

theorem unitaryAngular_j : φ.unitaryAngular.toFun RealWeil.j = φ.toFun RealWeil.j := by
  change φ.toFun (realAngular _) = _
  rw [ArchimedeanClassical.realAngular_j]

end ClassicalAdjoint.Parameter

namespace SmoothModel.Wall.Heisenberg.WeightChain

open private complex_entry from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergPlane

variable (c : WeightChain L β)

theorem ratio_one : c.ratio φ 1 = 1 := by simp [ratio, φ.toFun_one]

theorem ratio_mul (z w : ComplexWeil) :
    c.ratio φ (RealWeil.ofComplex (z * w)) =
      c.ratio φ (RealWeil.ofComplex z) * c.ratio φ (RealWeil.ofComplex w) := by
  let X := Matrix.single c.i c.j (1 : ℂ)
  have h := congrArg (fun A => A c.i c.j)
    (adjoint_mul component_square φ (RealWeil.ofComplex z) (RealWeil.ofComplex w) X)
  rw [← map_mul, complex_entry c φ, complex_entry c φ, complex_entry c φ,
    show X c.i c.j = 1 from Matrix.single_apply_same _ _ _, mul_one, mul_one] at h
  exact h

/-- The ratio defines a continuous character on the subgroup with trivial diagram action. -/
def ratioCharacter : ComplexWeil →ₜ* ℂˣ where
  toFun z := Units.mk0 _ (c.ratio_ne φ (RealWeil.ofComplex z))
  map_one' := Units.ext (by change c.ratio φ (RealWeil.ofComplex 1) = 1; rw [map_one, c.ratio_one])
  map_mul' z w := Units.ext (c.ratio_mul φ z w)
  continuous_toFun := by
    apply Units.isEmbedding_val₀.continuous_iff.mpr
    have h := φ.continuous.comp RealWeil.ofComplex.continuous
    exact ((Units.continuous_val.comp h).matrix_elem c.i c.i).mul
      ((Units.continuous_coe_inv.comp h).matrix_elem c.j c.j)

/-- The inducing character, without removing the radial part. -/
def planeCharacter : ComplexCharacterData := complexCharacterData (c.ratioCharacter φ)

theorem planeCharacter_eq (z : ComplexWeil) :
    ((c.planeCharacter φ).character z : ℂ) = c.ratio φ (RealWeil.ofComplex z) := rfl

theorem angular_exponent : (c.planeCharacter φ.unitaryAngular).exponent = 0 := by
  apply (ArchimedeanClassical.RelativeGrading.exponent_zero_iff _).mpr
  intro z hz
  change c.ratio φ (realAngular (RealWeil.ofComplex z)) = 1
  rw [realAngular_ofComplex, complexAngular_positive hz, map_one, c.ratio_one]

theorem angular_weight {z : ComplexWeil} (hz : ‖(z : ℂ)‖ = 1) :
    c.ratio φ (RealWeil.ofComplex z) = (z : ℂ) ^ (c.planeCharacter φ.unitaryAngular).weight := by
  have he := (c.planeCharacter φ.unitaryAngular).character_eq z
  rw [c.planeCharacter_eq, hz, Complex.ofReal_one, div_one, Complex.one_cpow, mul_one] at he
  change c.ratio φ (RealWeil.ofComplex (complexAngular z)) = _ at he
  rwa [complexAngular_unit hz] at he

end SmoothModel.Wall.Heisenberg.WeightChain
end Langlands.Endoscopy.GenericIntertwining
