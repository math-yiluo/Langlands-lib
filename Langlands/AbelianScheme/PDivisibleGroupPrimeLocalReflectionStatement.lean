import Langlands.AbelianScheme.PDivisibleGroupPrimeLocal

/-! # Reflection of prime-local integrality by the p-divisible group -/

open CategoryTheory AlgebraicGeometry

universe u

namespace Langlands.AbelianScheme

/-- Over a perfect field of characteristic `p`, a rational abelian homomorphism
acting integrally on the `p`-divisible group has denominator prime to `p`. -/
def PDivisibleGroupPrimeLocalReflectionStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
    (A B : AbelianScheme (Spec (CommRingCat.of k))) (f : Hom0 A B)
    (h : A.pDivisibleGroup p ⟶ B.pDivisibleGroup p),
    (rationalPDivisibleGroupFunctor (CommRingCat.of k) p).map
      (f : Rationalization.of A ⟶ Rationalization.of B) = PDivisibleGroup.RationalHom.ofHom h →
    ∃ g : HomP p A B, homPToHom0 p A B g = f

end Langlands.AbelianScheme
