import Langlands.AbelianScheme.PotentialSemistableReductionStatement

/-! # Groups with a finite-kernel homomorphism to a semiabelian group -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- Over an algebraically closed field, a smooth connected commutative algebraic group with a
homomorphism of finite kernel to an extension of an abelian variety by a split torus is itself
an extension of an abelian variety by a split torus. -/
def FiniteKernelSplitSemiabelianStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k]
    (G G' : CommGroupScheme (Spec (CommRingCat.of k))),
    Smooth G.X.hom → QuasiCompact G.X.hom → ConnectedSpace G.X.left →
    Nonempty (SplitSemiabelianPresentation G') →
    ∀ φ : G ⟶ G', IsFinite (CommGroupScheme.kernel φ).X.hom →
      Nonempty (SplitSemiabelianPresentation G)

end Langlands.AbelianScheme
