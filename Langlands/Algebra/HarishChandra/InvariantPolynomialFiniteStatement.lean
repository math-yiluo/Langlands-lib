import Langlands.Algebra.HarishChandra.HarishChandraIsomorphismStatement

/-!
# Finiteness over Weyl invariants
-/

universe u v

namespace Langlands.Algebra.HarishChandra

/-- If the root-reflection group is finite, the symmetric algebra is finite
over the subalgebra of polynomials with invariant evaluation. -/
def InvariantPolynomialFiniteStatement : Prop :=
  ∀ (k : Type u) [Field k] [Infinite k] (L : Type v)
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
    (H : LieSubalgebra k L) [Finite (rootReflectionGroup H)],
    Module.Finite (reflectionInvariantSubalgebra H) (SymmetricAlgebra k H)

end Langlands.Algebra.HarishChandra
