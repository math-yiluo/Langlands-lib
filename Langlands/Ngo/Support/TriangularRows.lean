import Langlands.Ngo.Support.SupportFiltration

/-! # The filtration of a split vector space with triangular cap operators -/

noncomputable section

universe u v w t r s

open scoped DirectSum

namespace Langlands.Ngo.Support

/-- Row `i` has ordinary degree `-i`. After an exterior generator acts on one
column, the higher indexed rows vanish and row `i` has its given action. -/
def TriangularGenerators {F : Type u} [Field F] (V : Type v) [AddCommGroup V] [Module F V]
    {H : Type w} [AddCommGroup H] [Module F H] [Module (ExteriorAlgebra F V) H]
    {D : ℤ → Type t} [∀ j, AddCommGroup (D j)] [∀ j, Module F (D j)]
    [∀ j, Module (ExteriorAlgebra F V) (D j)] (e : H ≃ₗ[F] ⨁ j, D j) : Prop :=
  ∀ (v : V) (i : ℤ) (x : D i) (j : ℤ), i ≤ j →
    e (ExteriorAlgebra.ι F v • e.symm (DirectSum.of D i x)) j =
      ExteriorAlgebra.ι F v • (DirectSum.of D i x) j

/-- Construct the exterior-stable filtration and the support comparison on
its layers from a vector-space splitting with triangular generator matrices. -/
def TriangularRowsStatement : Prop :=
  ∀ (F : Type u) [Field F] (V : Type v) [AddCommGroup V] [Module F V],
  let A := ExteriorAlgebra F V
  ∀ (H : Type w) [AddCommGroup H] [Module F H] [Module.Finite F H]
    [Module A H] [IsScalarTower F A H]
    (D : ℤ → Type t) [∀ j, AddCommGroup (D j)] [∀ j, Module F (D j)]
    [∀ j, Module A (D j)] [∀ j, IsScalarTower F A (D j)]
    (e : H ≃ₗ[F] ⨁ j, D j), TriangularGenerators V e →
  ∀ (k : ℤ) (M : Type r) [AddCommGroup M] [Module A M]
    (J : Type s) (R : J → ℤ → Type t) [∀ i m, AddCommGroup (R i m)] [∀ i m, Module A (R i m)],
    (∀ j, j ≠ k → Nonempty (D j ≃ₗ[A] ⨁ i, R i (-j))) →
    (∃ (b : M →ₗ[A] D k) (p : D k →ₗ[A] M), Function.LeftInverse p b) →
      SupportLayers A H M k J R

end Langlands.Ngo.Support
