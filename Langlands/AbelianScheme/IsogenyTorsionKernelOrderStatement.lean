import Langlands.AbelianScheme.IsogenySpecialization
import Langlands.AbelianScheme.TorsionFunctor
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # The p-part of the degree from a finite torsion level -/

open AlgebraicGeometry CategoryTheory

namespace Langlands.AbelianScheme

universe u

/-- At a level at least the valuation of the degree, restriction to p-power
 torsion preserves the p-part of the scheme-theoretic kernel order. -/
def IsogenyTorsionKernelOrderStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [IsAlgClosed k],
    (∀ m : ℕ, ¬ p ∣ m → (m : k) ≠ 0) →
    ∀ {A B : AbelianScheme (Spec (CommRingCat.of k))} (f : A ⟶ B), IsIsogeny f →
    ∀ (x : Spec (CommRingCat.of k)) (y : B.X.left) (n : ℕ),
    padicValNat p ((hom f).finrank y) ≤ n →
    padicValNat p ((GroupScheme.kernel (GroupScheme.torsionMap (groupHom f)
      ((p ^ n : ℕ) : ℤ))).X.hom.finrank x) = padicValNat p ((hom f).finrank y)

end Langlands.AbelianScheme
