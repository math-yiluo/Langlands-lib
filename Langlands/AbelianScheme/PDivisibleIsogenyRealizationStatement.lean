import Langlands.AbelianScheme.PDivisibleGroupFunctor
import Langlands.AbelianScheme.IsogenySpecialization

/-! # Realization of isogenies of abelian torsion towers -/

open CategoryTheory AlgebraicGeometry

universe u
namespace Langlands.AbelianScheme

/-- Realize a prescribed integral map out of the abelian tower with an inverse
up to a power of the characteristic, retaining the identification of the target. -/
def PDivisibleIsogenyRealizationStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
    (A : AbelianScheme (Spec (CommRingCat.of k)))
    (H : PDivisibleGroup (CommRingCat.of k) p)
    (f : A.pDivisibleGroup p ⟶ H) (g : H ⟶ A.pDivisibleGroup p) (n : ℕ),
    f ≫ g = p ^ n • 𝟙 (A.pDivisibleGroup p) → g ≫ f = p ^ n • 𝟙 H →
    ∃ (B : AbelianScheme (Spec (CommRingCat.of k))) (q : A ⟶ B) (s : B ⟶ A)
      (e : H ≅ B.pDivisibleGroup p),
      IsIsogeny q ∧ q ≫ s = p ^ n • 𝟙 A ∧ s ≫ q = p ^ n • 𝟙 B ∧
      f ≫ e.hom = (pDivisibleGroupFunctor (CommRingCat.of k) p).map q ∧
      e.inv ≫ g = (pDivisibleGroupFunctor (CommRingCat.of k) p).map s

end Langlands.AbelianScheme
