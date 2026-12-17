import Langlands.AbelianScheme.CommutativeChevalleyStatement
import WeilConjectures.AlgebraicGeometry.SchemeFrobenius

/-! # Quasi-lifts of abelian quotients over finite fields -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- A finite-field abelian quotient with affine kernel admits a quasi-lift.
The factorization through a descended Frobenius polynomial also controls
Frobenius-equivariant sections on rational Tate modules. -/
def FiniteFieldQuasiLiftStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (P : CommGroupScheme (Spec (.of k)))
    (A : AbelianScheme (Spec (.of k))) (q : P ⟶ A.toCommGroupScheme),
    Flat (CommGroupScheme.hom q) → LocallyOfFinitePresentation (CommGroupScheme.hom q) →
    Surjective (CommGroupScheme.hom q) → IsAffineHom (CommGroupScheme.kernel q).X.hom →
    ∃ (N : ℕ) (a : A.toCommGroupScheme ⟶ P), 0 < N ∧ a ≫ q = N • 𝟙 A.toCommGroupScheme ∧
      ∃ (e m : ℕ) (F : P ⟶ P) (d : A.toCommGroupScheme ⟶ P)
        (b : A.toCommGroupScheme ⟶ A.toCommGroupScheme),
        0 < m ∧ CommGroupScheme.hom F = P.X.hom.absoluteFrobenius m ∧
        q ≫ d = (Nat.card k ^ e) • (F - (Nat.card k ^ m) • 𝟙 P) ∧ a = b ≫ d

end Langlands.AbelianScheme
