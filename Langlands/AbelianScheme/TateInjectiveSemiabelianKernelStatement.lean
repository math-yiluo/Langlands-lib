import Langlands.AbelianScheme.PotentialSemistableReductionStatement
import Langlands.AbelianScheme.Tate.PrimeAdic

/-! # Abelian quotients detected through a Tate-injective map to a semiabelian group -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- Let `k` be an algebraically closed field and `ℓ` a prime different from the characteristic
of `k`. Let `G` be a smooth, quasi-compact, connected commutative group scheme over `k`, let
`G'` be a commutative group scheme over `k` with a split semiabelian presentation `P'` (an
extension of the abelian variety `P'.quotient` by a split torus), and let `ψ : G ⟶ G'` be a
homomorphism whose map of rational `ℓ`-adic Tate modules on `k`-points is injective. Then for
every homomorphism `q : G ⟶ B` to an abelian variety over `k`, the rational Tate map of `q`
vanishes on the kernel of the rational Tate map of `ψ` followed by the quotient map of `P'`. -/
def TateInjectiveSemiabelianKernelStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : k) ≠ 0 →
    ∀ (G G' : CommGroupScheme (Spec (CommRingCat.of k))),
      Smooth G.X.hom → QuasiCompact G.X.hom → ConnectedSpace G.X.left →
    ∀ (P' : SplitSemiabelianPresentation G') (ψ : G ⟶ G'),
      Function.Injective (GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
        (CommGroupScheme.groupHom ψ)) →
    ∀ (B : AbelianScheme (Spec (CommRingCat.of k))) (q : G ⟶ B.toCommGroupScheme)
      (x : GroupScheme.Tate.PrimeAdic.Rational G.toGrp (Over.mk (𝟙 _)) ℓ),
      GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
          (CommGroupScheme.groupHom (ψ ≫ P'.quotientMap)) x = 0 →
        GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
          (CommGroupScheme.groupHom q) x = 0

end Langlands.AbelianScheme
