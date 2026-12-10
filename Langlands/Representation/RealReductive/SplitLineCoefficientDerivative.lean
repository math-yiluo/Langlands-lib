import Langlands.Representation.RealReductive.GlobalizationUniqueness
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.ParabolicLanglands
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Matrix coefficient derivatives on affine split lines -/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Differentiating a matrix coefficient on an affine split line applies the real Lie
derivative in the line direction to its source vector. -/
def SplitLineCoefficientDerivativeStatement : Prop :=
  ∀ (P : ParabolicPair R) (π : HilbertRepresentation.{v, w} G) (g : G) (T Y : P.splitPart)
    (x : π.Space) (y : harishChandraSpace R π.toFrechet) (s : ℝ),
    HasDerivAt (fun t : ℝ => ⟪x, π.action (g * P.splitPartExp (T + t • Y)) y.val⟫_ℂ)
      ⟪x, π.action (g * P.splitPartExp (T + s • Y))
        (harishChandraRealDerivative R π.toFrechet (Submodule.inclusion P.splitPart_le Y) y).val⟫_ℂ
      s

theorem splitLineCoefficientDerivative : SplitLineCoefficientDerivativeStatement (R := R) := by
  intro P π g T Y x y s
  let X := Submodule.inclusion P.splitPart_le Y
  have hgroup (t : ℝ) :
      g * (P.splitPartExp (T + t • Y) : G) = (g * P.splitPartExp T) * R.exp (t • X) := by
    rw [P.splitPartExp_add, Subgroup.coe_mul, mul_assoc, P.coe_splitPartExp]
    rfl
  have hact (t : ℝ) (z : π.Space) :
      π.action (g * P.splitPartExp (T + t • Y)) z =
        π.action (g * P.splitPartExp T) (π.action (R.exp (t • X)) z) := by
    rw [hgroup, map_mul, mul_apply_eq_comp]
  have horbit := hasDerivAt_action_exp_smul π (hasLieDerivativeFrechet_of_mem y.property.2 X) s
  have h := (((innerSL ℂ x).comp (π.action (g * P.splitPartExp T))).restrictScalars ℝ).hasFDerivAt
    |>.comp_hasDerivAt s horbit
  convert h using 1
  · funext t
    exact congrArg (inner ℂ x) (hact t y.val)
  · exact congrArg (inner ℂ x) (hact s (harishChandraRealDerivative R π.toFrechet X y).val)

end Langlands.RealReductive
