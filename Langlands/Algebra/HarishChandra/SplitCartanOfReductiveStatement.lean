import Langlands.Algebra.HarishChandra.ParabolicIndependenceStatement
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.Semisimple.Basic

/-!
# Split Cartans of complex reductive Lie algebras
-/

universe u

namespace Langlands.Algebra.HarishChandra

/-- In a finite-dimensional complex Lie algebra with central radical, every
nilpotent, self-normalizing Cartan satisfies the split Cartan conditions.
The semisimple root-space facts are in Humphreys, §§8.1–8.4 and §15.3. -/
def SplitCartanOfReductiveStatement : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [LieAlgebra.HasCentralRadical ℂ L] (H : LieSubalgebra ℂ L),
      H.IsCartanSubalgebra → IsSplitCartan H

end Langlands.Algebra.HarishChandra
