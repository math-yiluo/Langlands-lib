import Langlands.AbelianScheme.CommutativeChevalleyStatement

/-! # Quasi-lifts over algebraic extensions of finite fields -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- A positive multiple of the identity of an abelian quotient with affine
kernel lifts over an algebraic extension of a finite field. -/
def GeometricQuasiLiftStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Finite F] [Algebra F K] [Algebra.IsAlgebraic F K]
    (P : CommGroupScheme (Spec (.of K))) [Smooth P.X.hom] [GeometricallyConnected P.X.hom]
    (A : AbelianScheme (Spec (.of K))) (q : P ⟶ A.toCommGroupScheme),
    Flat (CommGroupScheme.hom q) → LocallyOfFinitePresentation (CommGroupScheme.hom q) →
    Surjective (CommGroupScheme.hom q) → IsAffineHom (CommGroupScheme.kernel q).X.hom →
    ∃ (N : ℕ) (a : A.toCommGroupScheme ⟶ P), 0 < N ∧ a ≫ q = N • 𝟙 A.toCommGroupScheme

end Langlands.AbelianScheme
