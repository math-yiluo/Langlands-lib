import Langlands.AbelianScheme.GroupScheme
import Langlands.GroupScheme.HomScheme.MultiplicativeTargetEtale
import WeilConjectures.AlgebraicGeometry.Morphisms.AbsoluteFrobenius

/-! # Relative Frobenius of commutative group schemes over a field -/

noncomputable section

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Langlands

open GroupScheme.HomScheme

/-- Relative Frobenius is a natural family of homomorphisms to the Frobenius twist.
Its composite with the first projection is absolute Frobenius and pulls global sections
back to their `p`th powers. -/
def CommGroupRelativeFrobeniusStatement (p : ℕ) [Fact p.Prime] (k : Type u)
    [Field k] [CharP k p] : Prop :=
  letI : Algebra k k := (frobenius k p).toAlgebra
  let B := CommGroupScheme.baseChange (specBase k k)
  ∃ r : ∀ G : CommGroupScheme (Spec (CommRingCat.of k)), G ⟶ B.obj G,
    (∀ G : CommGroupScheme (Spec (CommRingCat.of k)), ∃ h : (p : Γ(G.X.left, ⊤)) = 0,
      (r G).toMul.hom.hom.left ≫ pullback.fst G.X.hom (specBase k k) =
        G.X.left.iterateFrobenius (Fact.out : p.Prime) h 1) ∧
    (∀ (G H : CommGroupScheme (Spec (CommRingCat.of k))) (f : G ⟶ H), f ≫ r H = r G ≫ B.map f) ∧
    ∀ (G : CommGroupScheme (Spec (CommRingCat.of k))) (a : Γ(G.X.left, ⊤)),
      (r G).toMul.hom.hom.left.appTop ((pullback.fst G.X.hom (specBase k k)).appTop a) = a ^ p

end Langlands
end
