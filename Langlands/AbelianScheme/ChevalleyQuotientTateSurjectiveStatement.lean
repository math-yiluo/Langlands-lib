import Langlands.AbelianScheme.Basic
import Langlands.AbelianScheme.Tate.PrimeAdic
import Langlands.GroupScheme.Torus.KernelCocharacters

/-! # Surjectivity of the `ℓ`-adic Tate module map of a Chevalley quotient -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- Right exactness of `ℓ`-adic Tate modules for a Chevalley decomposition. Let `k` be an
algebraically closed field, `ℓ` a prime different from the characteristic of `k`, `G` a
commutative group scheme over `k`, `B` an abelian variety over `k`, and `q : G → B` a smooth
surjective homomorphism whose scheme-theoretic kernel is smooth, affine and connected. Then
the map of integral `ℓ`-adic Tate modules induced by `q` on `k`-points is surjective. -/
def ChevalleyQuotientTateSurjectiveStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : k) ≠ 0 →
    ∀ (G : CommGroupScheme (Spec (CommRingCat.of k)))
      (B : AbelianScheme (Spec (CommRingCat.of k))) (q : G ⟶ B.toCommGroupScheme),
      Smooth (CommGroupScheme.hom q) → Surjective (CommGroupScheme.hom q) →
      Smooth (CommGroupScheme.kernel q).X.hom → IsAffineHom (CommGroupScheme.kernel q).X.hom →
      ConnectedSpace (CommGroupScheme.kernel q).X.left →
      Function.Surjective
        (GroupScheme.Tate.PrimeAdic.map (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ℓ
          (CommGroupScheme.groupHom q))

end Langlands.AbelianScheme
