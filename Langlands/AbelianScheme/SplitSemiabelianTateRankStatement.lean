import Langlands.AbelianScheme.PotentialSemistableReductionStatement
import Langlands.AbelianScheme.Tate.PrimeAdic

/-! # The rank of the `ℓ`-adic Tate module of an extension of an abelian variety by a split torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- Rank of the rational `ℓ`-adic Tate module of a semiabelian variety. Let `k` be an
algebraically closed field, `ℓ` a prime different from the characteristic of `k`, and `G` a
commutative group scheme over `k`, smooth of relative dimension `n`, that is an extension of
an abelian variety by a split torus of rank `μ`. Then the rational `ℓ`-adic Tate module of
`G` at its `k`-points is finite dimensional of dimension `2 n - μ`. -/
def SplitSemiabelianTateRankStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : k) ≠ 0 →
    ∀ (G : CommGroupScheme (Spec (CommRingCat.of k))) (n : ℕ),
      SmoothOfRelativeDimension n G.X.hom →
    ∀ P : SplitSemiabelianPresentation G,
      FiniteDimensional ℚ_[ℓ] (GroupScheme.Tate.PrimeAdic.Rational G.toGrp (Over.mk (𝟙 _)) ℓ) ∧
        Module.finrank ℚ_[ℓ]
            (GroupScheme.Tate.PrimeAdic.Rational G.toGrp (Over.mk (𝟙 _)) ℓ) + P.torusRank =
          2 * n

end Langlands.AbelianScheme
