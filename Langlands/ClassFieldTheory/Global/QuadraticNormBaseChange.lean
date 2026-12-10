import Batteries.Tactic.OpenPrivate
import Langlands.ClassFieldTheory.Global.CofiniteQuadraticNorm

/-! # Base change of the quadratic norm algebra -/

noncomputable section

open scoped TensorProduct
open private quadraticBaseChange from Langlands.ClassFieldTheory.Global.CofiniteQuadraticNorm

local notation "baseChangeEquivalence" => quadraticBaseChange

namespace Langlands.ClassFieldTheory.Global

universe u

/-- Base change of the quadratic algebra for the form `x² - d * y²`. -/
def quadraticBaseChange {F R : Type u} [Field F] [CommRing R] [Algebra F R]
    (d : F) : R ⊗[F] QuadraticAlgebra F d 0 ≃ₐ[R]
      QuadraticAlgebra R (algebraMap F R d) (algebraMap F R 0) :=
  baseChangeEquivalence d

end Langlands.ClassFieldTheory.Global
