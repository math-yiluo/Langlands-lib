import Langlands.AlgebraicGeometry.IndSchemePresentation.AffineImmersion
import Langlands.GroupScheme.Loop.Grassmannian
import Langlands.GroupScheme.GeneralLinear
import Langlands.GroupScheme.Reductive.Basic

/-! # The affine Grassmannian of a reductive group is closed in a general linear one -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.Loop

/-- For a field `K` and a reductive group scheme `G` over `Spec K[[t]]`, the affine Grassmannian
of `G` on commutative `K`-algebras admits, for some `r`, a closed immersion on affine tests into
the affine Grassmannian of `GL_r` over `K[[t]]`. -/
def ReductiveLinearClosedEmbeddingStatement : Prop :=
  ∀ (K : Type u) [Field K] (G : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))),
    GroupScheme.IsReductive G →
      ∃ (r : ℕ) (α : grassmannian (k := CommRingCat.of K) G ⟶
          grassmannian (k := CommRingCat.of K)
            (GeneralLinear.groupScheme (Fin r) (CommRingCat.of (PowerSeries K)))),
        IsClosedImmersionOnAffines α

end Langlands.GroupScheme.Loop
