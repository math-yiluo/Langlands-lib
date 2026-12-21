import Langlands.Geometry.Perverse.SimpleLisseRealization
import Langlands.Geometry.Perverse.LisseBoundary

/-! # Generic purity of a simple perverse sheaf with lisse cohomology -/

universe u

open AlgebraicGeometry CategoryTheory Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

/-- On a dense affine open the restriction is simple and pure, with the
weight still bounded by the given upper bound for the Weil realization. -/
def SimpleLissePureStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ι : PadicAlgCl ℓ →+* ℂ) (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] [IsAffine X.left] [IrreducibleSpace X.left]
    [AlgebraicGeometry.IsReduced X.left] (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (K : Heart ℓ X.left) [Simple K] (w : ℝ),
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
    LisseCohomology ℓ K.obj → ((weilRealization k ℓ X).obj K.obj).IsMixedOfWeightsAtMost ι w →
    ∃ (Y : Over (Spec (.of k))) (_ : LocallyOfFiniteType Y.hom) (_ : QuasiCompact Y.hom)
      (_ : IsSeparated Y.hom) (j : Y ⟶ X) (_ : IsOpenImmersion j.left) (_ : QuasiCompact j.left)
      (h : PreservesHeart ℓ j.left), DenseRange j.left.base ∧ IsAffine Y.left ∧
      Simple ((restrictHeart ℓ j.left h).obj K) ∧
      ∃ v ≤ w, ArithmeticPure ι v Y ((pull ℓ j.left).obj K.obj)

end Langlands.Geometry.Perverse
