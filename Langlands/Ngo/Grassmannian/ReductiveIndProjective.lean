import Langlands.AlgebraicGeometry.IndSchemePresentation
import Langlands.Algebra.Category.CommAlgCatExtendScalars
import Langlands.GroupScheme.Loop.Grassmannian
import Langlands.GroupScheme.Reductive.Basic

/-! # Ind-projectivity of the affine Grassmannian of a reductive group on a disc -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Ngo

/-- Ngô §3.1, p. 39: for a finite field `k`, a finite extension `K` of `k` and a reductive
group scheme `G` over `Spec K[[t]]`, the functor sending a commutative `k`-algebra `A` to the
isomorphism classes of `G`-torsors on `Spec (K ⊗[k] A)[[t]]` with a section over the punctured
disc has a presentation by projective schemes over `k` with closed immersions as transitions. -/
def ReductiveGrassmannianIndProjectiveStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Finite k] [Field K] [Algebra k K] [Module.Finite k K]
    (G : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))),
    GroupScheme.IsReductive G →
      ∃ P : IndSchemePresentation
          (CommAlgCat.extendScalars (CommRingCat.of k) K ⋙
            GroupScheme.Loop.grassmannian (k := CommRingCat.of K) G),
        P.Projective

end Langlands.Ngo
