import Langlands.AbelianScheme.GroupScheme
import Langlands.GroupScheme.Reductive.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Rosenlicht's dichotomy for smooth connected commutative field groups -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- A nonproper smooth connected commutative algebraic group over an algebraically
closed field contains a positive-dimensional smooth connected affine closed subgroup. -/
def CommutativeRosenlichtDichotomyStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (G : CommGroupScheme (Spec (CommRingCat.of k))),
    Smooth G.X.hom → QuasiCompact G.X.hom → ConnectedSpace G.X.left →
    ¬ IsProper G.X.hom →
      ∃ (N : GroupScheme (Spec (CommRingCat.of k))) (i : N ⟶ G.toGrp) (d : ℕ),
        IsClosedSubgroup i ∧ IsAffineHom N.X.hom ∧ ConnectedSpace N.X.left ∧
          SmoothOfRelativeDimension (d + 1) N.X.hom

end Langlands.GroupScheme
