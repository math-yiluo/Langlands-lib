import Langlands.AbelianScheme.Basic
import Langlands.AbelianScheme.Tate.PrimeAdic
import Langlands.GroupScheme.Torus.KernelCocharacters

/-! # The rank of the `ℓ`-adic Tate module of a commutative algebraic group -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- Rank of the rational `ℓ`-adic Tate module of a smooth connected commutative algebraic
group. Let `k` be an algebraically closed field, `ℓ` a prime different from the characteristic
of `k`, and `G` a smooth, quasi-compact, connected commutative group scheme over `k` of
relative dimension `n`. Let `q : G → B` be a smooth surjective homomorphism onto an abelian
variety of dimension `a` whose scheme-theoretic kernel is smooth, affine and connected (a
Chevalley decomposition). Then the rational `ℓ`-adic Tate module of `G` at its `k`-points is
finite dimensional of dimension at most `n + a`, and if the dimension equals `n + a` then
the kernel of `q` is a torus. -/
def CommutativeChevalleyTateRankStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : k) ≠ 0 →
    ∀ (G : CommGroupScheme (Spec (CommRingCat.of k))) (n : ℕ),
      SmoothOfRelativeDimension n G.X.hom → QuasiCompact G.X.hom → ConnectedSpace G.X.left →
    ∀ (B : AbelianScheme (Spec (CommRingCat.of k))) (a : ℕ), B.HasRelativeDimension a →
    ∀ (q : G ⟶ B.toCommGroupScheme),
      Smooth (CommGroupScheme.hom q) → Surjective (CommGroupScheme.hom q) →
      Smooth (CommGroupScheme.kernel q).X.hom → IsAffineHom (CommGroupScheme.kernel q).X.hom →
      ConnectedSpace (CommGroupScheme.kernel q).X.left →
      FiniteDimensional ℚ_[ℓ] (GroupScheme.Tate.PrimeAdic.Rational G.toGrp (Over.mk (𝟙 _)) ℓ) ∧
        Module.finrank ℚ_[ℓ]
            (GroupScheme.Tate.PrimeAdic.Rational G.toGrp (Over.mk (𝟙 _)) ℓ) ≤ n + a ∧
        (Module.finrank ℚ_[ℓ]
            (GroupScheme.Tate.PrimeAdic.Rational G.toGrp (Over.mk (𝟙 _)) ℓ) = n + a →
          GroupScheme.IsTorus (CommGroupScheme.kernel q).toGrp)

end Langlands.AbelianScheme
