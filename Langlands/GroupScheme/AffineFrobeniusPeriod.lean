import Langlands.AbelianScheme.GroupScheme
import WeilConjectures.AlgebraicGeometry.SchemeFrobenius
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! # Frobenius on affine commutative groups over finite fields -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- The group endomorphism underlying the `m`-th iterate of the `#k`-power Frobenius. -/
def IsCardinalFrobenius {k : Type u} [Field k] [Finite k]
    (G : CommGroupScheme (Spec (CommRingCat.of k))) (m : ℕ) (F : G ⟶ G) : Prop :=
  CommGroupScheme.hom F = G.X.hom.absoluteFrobenius m

/-- Frobenius is functorial, and on an affine commutative group of finite type
some positive iterate agrees with the corresponding scalar after multiplication
by a power of the cardinality of the base field. -/
def AffineFrobeniusPeriodStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k],
    (∀ (G : CommGroupScheme (Spec (CommRingCat.of k))) (m : ℕ),
      ∃! F : G ⟶ G, IsCardinalFrobenius G m F) ∧
    (∀ (G H : CommGroupScheme (Spec (CommRingCat.of k))) (m : ℕ)
      (F : G ⟶ G) (F' : H ⟶ H), IsCardinalFrobenius G m F →
      IsCardinalFrobenius H m F' → ∀ f : G ⟶ H, F ≫ f = f ≫ F') ∧
    ∀ G : CommGroupScheme (Spec (CommRingCat.of k)),
      IsAffineHom G.X.hom → LocallyOfFiniteType G.X.hom →
      ∃ e m : ℕ, 0 < m ∧ ∀ F : G ⟶ G, IsCardinalFrobenius G m F →
        (Nat.card k ^ e) • F = (Nat.card k ^ (m + e)) • (𝟙 G)

end Langlands.GroupScheme
