import Langlands.AbelianScheme.PotentialSemistableReductionStatement
import Mathlib.Topology.KrullDimension

/-! # A finite-kernel criterion through the torsion of a semiabelian group -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

/-- Let `k` be an algebraically closed field and `ℓ` a prime different from the characteristic
of `k`. Let `G` be a commutative group scheme over `k`, smooth of relative dimension `d` and
quasi-compact, and let `G'` be a commutative group scheme over `k` that is an extension of an
abelian variety by a split torus. Let `ψ : G ⟶ G'` and `ε : G' ⟶ G'` be homomorphisms such
that `ε` maps every `k`-point of `G'` of `ℓ`-power order into the image of the `k`-points of
`G` under `ψ`, and such that the image of `ε` (a subspace of the underlying space of `G'`)
has topological Krull dimension at least `d`. Then the kernel of `ψ` is finite over `k`. -/
def SemiabelianTorsionImageFiniteKernelStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : k) ≠ 0 →
    ∀ (G G' : CommGroupScheme (Spec (.of k))) (d : ℕ),
      SmoothOfRelativeDimension d G.X.hom → QuasiCompact G.X.hom →
      Nonempty (SplitSemiabelianPresentation G') →
    ∀ (ψ : G ⟶ G') (ε : G' ⟶ G'),
      (∀ (x : Over.mk (𝟙 (Spec (.of k))) ⟶ G'.toGrp.X) (m : ℕ), x ^ (ℓ ^ m) = 1 →
        ∃ y : Over.mk (𝟙 (Spec (.of k))) ⟶ G.toGrp.X,
          y ≫ (CommGroupScheme.groupHom ψ).hom.hom = x ≫ (CommGroupScheme.groupHom ε).hom.hom) →
      (d : WithBot ℕ∞) ≤
        topologicalKrullDim (Set.range (CommGroupScheme.groupHom ε).hom.hom.left.base) →
      IsFinite (CommGroupScheme.kernel ψ).X.hom

end Langlands.AbelianScheme
