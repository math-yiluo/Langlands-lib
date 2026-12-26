import Langlands.Ngo.Hitchin.BunStack
import Langlands.Ngo.Hitchin.RigidifiedRepresentation

/-! # Descent of torsors in a family of parameters -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {C : Over X.left}
  (J : CommGroupScheme C.left) (a : Parameter X C A)

/-- Changing the structural map to the parameter preserves pullbacks. -/
instance parameterTests_preservesPullbacks :
    PreservesLimitsOfShape WalkingCospan (parameterTests X a) where
  preservesLimit {D} := by
    have : PreservesLimitsOfShape WalkingCospan (Over.map A.hom) := by
      constructor
      intro K
      have : PreservesLimit K (Over.map A.hom ⋙ Over.forget B) :=
        inferInstanceAs (PreservesLimit K (Over.forget A.left))
      exact preservesLimit_of_reflects_of_preserves _ (Over.forget B)
    have : PreservesLimit D (parameterTests X a ⋙ Over.forget C.left) :=
      inferInstanceAs (PreservesLimit D (Over.map A.hom ⋙ Over.pullback X.hom ⋙ Over.forget X.left))
    exact preservesLimit_of_reflects_of_preserves _ (Over.forget C.left)

/-- The test family of curves above a covering sieve covers the original
family of curves, also when viewed over the coefficient scheme. -/
theorem parameterTests_coverPreserving :
    CoverPreserving (Scheme.fppfTopology.over A.left) (Scheme.fppfTopology.over C.left)
      (parameterTests X a) where
  cover_preserve {T R} hR := by
    have h₁ := (Scheme.fppfTopology.over_map_coverPreserving A.hom).cover_preserve hR
    have h₂ := (Scheme.fppfTopology.coverPreserving_overPullback X.hom).cover_preserve h₁
    have h₃ := (Scheme.fppfTopology.over_forget_coverPreserving X.left).cover_preserve h₂
    change (R.functorPushforward (parameterTests X a)).functorPushforward (Over.forget C.left) ∈
      Scheme.fppfTopology ((parameterTests X a).obj T).left
    rw [← Sieve.functorPushforward_comp]
    rw [← Sieve.functorPushforward_comp, ← Sieve.functorPushforward_comp] at h₃
    exact h₃

/-- The unframed Picard groupoids on schemes over the parameter scheme. -/
abbrev parameterStack : LocallyDiscrete (Over A.left)ᵒᵖ ⥤ᵖ Cat.{u+1,u+1} :=
  Langlands.CategoryTheory.StackPullback.reindex (parameterTests X a) (FppfTorsor.classifying J.toGrp)

/-- Effective fppf descent of the unframed objects and their arrows. -/
theorem parameterStack_isStack [IsAffineHom J.X.hom] :
    (parameterStack X J a).IsStack (Scheme.fppfTopology.over A.left) := by
  let := FppfTorsor.classifyingStackStatement J.toGrp
  exact Langlands.CategoryTheory.StackPullback.isStack_reindex _ _ _ _
    (parameterTests_coverPreserving X a)

end Langlands.Ngo.Hitchin
