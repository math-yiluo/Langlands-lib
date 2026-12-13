import Langlands.Representation.RealReductive.KFiniteMultiplierStatement
import Langlands.Representation.RealReductive.TwistedEulerPoincareFunctionStatement
import Langlands.Representation.RealReductive.TwistedEulerPoincarePrincipleStatement

/-! # Reduction of twisted Euler–Poincaré functions on the complex general linear group -/

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace

attribute [local instance] ClozelRealPlace.complexGroup_borelSpace

set_option autoImplicit false

universe w w₂

/-- The multiplier theorem and the twisted Euler–Poincaré principle imply existence
of a single test for the trace and both regular twisted orbital integral formulas. -/
def TwistedEulerPoincareFunctionReductionStatement (n : ℕ) : Prop :=
  (∀ R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n),
    KFiniteMultiplierStatement.{0, 0, w} R) →
  (∀ R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n),
    TwistedEulerPoincarePrincipleStatement.{0, 0, w, w₂} R) →
  TwistedEulerPoincareFunctionStatement.{w, w₂} n

end Langlands.RealReductive
