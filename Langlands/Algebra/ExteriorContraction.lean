import Langlands.Algebra.ExteriorSocle

/-! # Exterior generators and contractions -/

universe u v w z

namespace Langlands.Algebra

/-- Contractions against a basis imply freeness. A nonzero multiplication
of rank one from the exterior algebra then detects an isomorphism. -/
def ExteriorContractionStatement : Prop :=
  ∀ (F : Type u) [Field F] (V : Type v) [AddCommGroup V] [Module F V]
    (I : Type z) [LinearOrder I] [Fintype I] (b : Module.Basis I F V),
    (∀ (M : Type w) [AddCommGroup M] [Module F M] [Module (ExteriorAlgebra F V) M]
      [IsScalarTower F (ExteriorAlgebra F V) M] [Module.Finite F M] (D : I → M →ₗ[F] M),
      (∀ i j x, D i (ExteriorAlgebra.ι F (b j) • x) + ExteriorAlgebra.ι F (b j) • D i x =
        if i = j then x else 0) → Module.Free (ExteriorAlgebra F V) M) ∧
    ∀ (R : Type w) [Ring R] [Algebra F R] [Module.Finite F R]
      (f : ExteriorAlgebra F V →ₐ[F] R) (D : I → R →ₗ[F] R),
      (∀ i j x, D i (f (ExteriorAlgebra.ι F (b j)) * x) + f (ExteriorAlgebra.ι F (b j)) * D i x =
        if i = j then x else 0) →
      (∃ t, f t ≠ 0 ∧ ∀ x, ∃ c : F, f t * x = c • f t) → Function.Bijective f

end Langlands.Algebra
