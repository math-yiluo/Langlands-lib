import Langlands.GroupScheme.Absolute.Borel

/-! # Statement: every automorphism of a connected linear algebraic group fixes a Borel subgroup -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- **An automorphism fixes a Borel subgroup** (R. Steinberg, *Endomorphisms of linear
algebraic groups*, Mem. Amer. Math. Soc. 80 (1968), Theorem 7.2, for automorphisms). Let `H`
be a smooth, affine, connected group scheme over an algebraically closed field `K`, and `α` an
automorphism of `H`. Then `H` has a Borel subgroup `b : B ⟶ H` that `α` maps into itself:
there is an endomorphism `γ` of `B` with `γ ≫ b = b ≫ α`. -/
def AutomorphismStableBorelStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K]
    (H : GroupScheme (Spec (CommRingCat.of K))) [Smooth H.X.hom] [IsAffineHom H.X.hom]
    [ConnectedSpace H.X.left] (α : Aut H),
      ∃ (B : GroupScheme (Spec (CommRingCat.of K))) (b : B ⟶ H) (γ : B ⟶ B),
        IsBorelSubgroup b ∧ γ ≫ b = b ≫ α.asIso.hom

end Langlands.GroupScheme
