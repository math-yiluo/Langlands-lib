import Langlands.Representation.RealReductive.IntertwiningStatements
import Langlands.Representation.RealReductive.Instances.GeneralLinear

/-! # Real intertwining integrals for `GL_r(ℝ)` and `GL_r(ℂ)`

The convergence, meromorphic continuation and composition statements of
`Langlands.Representation.RealReductive.IntertwiningStatements` for the linear groups
`GL_r(ℝ)` (`glReal r`) and `GL_r(ℂ)` (`glComplex r`), with the trivial covering, every
parabolic pair and every continuous finite-dimensional representation `σ` of `M`. Both follow
from the general statements through `isFiniteCentralCover_id`.
-/

namespace Langlands.RealReductive

universe u₂

/-- **Intertwining integrals for `GL_r(ℝ)`**: `RealIntertwiningStatements` for `glReal r` with
the trivial covering. -/
def GLRealIntertwiningStatement (r : ℕ) : Prop :=
  RealIntertwiningStatements.{0, 0, 0, u₂} (glReal r) (MonoidHom.id _)

/-- **Intertwining integrals for `GL_r(ℂ)`**: `RealIntertwiningStatements` for `glComplex r`
with the trivial covering. -/
def GLComplexIntertwiningStatement (r : ℕ) : Prop :=
  RealIntertwiningStatements.{0, 0, 0, u₂} (glComplex r) (MonoidHom.id _)

/-- The general statements give the statement for `GL_r(ℝ)`. -/
theorem glRealIntertwiningStatement_of
    (h₁ : RealIntertwiningConvergenceStatement.{0, 0, 0, u₂})
    (h₂ : RealIntertwiningMeromorphicContinuationStatement.{0, 0, 0, u₂})
    (h₃ : RealIntertwiningCompositionStatement.{0, 0, 0, u₂}) (r : ℕ) :
    GLRealIntertwiningStatement.{u₂} r :=
  realIntertwiningStatements_of _ _ h₁ h₂ h₃ (isFiniteCentralCover_id _)

/-- The general statements give the statement for `GL_r(ℂ)`. -/
theorem glComplexIntertwiningStatement_of
    (h₁ : RealIntertwiningConvergenceStatement.{0, 0, 0, u₂})
    (h₂ : RealIntertwiningMeromorphicContinuationStatement.{0, 0, 0, u₂})
    (h₃ : RealIntertwiningCompositionStatement.{0, 0, 0, u₂}) (r : ℕ) :
    GLComplexIntertwiningStatement.{u₂} r :=
  realIntertwiningStatements_of _ _ h₁ h₂ h₃ (isFiniteCentralCover_id _)

end Langlands.RealReductive
