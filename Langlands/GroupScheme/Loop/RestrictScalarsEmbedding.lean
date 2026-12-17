import Langlands.AlgebraicGeometry.IndSchemePresentation.AffineImmersion
import Langlands.Algebra.Category.CommAlgCatExtendScalars
import Langlands.GroupScheme.Loop.Grassmannian
import Langlands.GroupScheme.GeneralLinear

/-! # Restriction of scalars embeds the general linear affine Grassmannian as a closed subfunctor -/

universe u

open CategoryTheory

namespace Langlands.GroupScheme.Loop

/-- For a finite separable field extension `K / k` of degree `d` and every `r`, the functor
`A ↦ grassmannian GL_r (K ⊗[k] A)` on commutative `k`-algebras, with `GL_r` over `K[[t]]`, admits
a closed immersion on affine tests into the affine Grassmannian of `GL_{r * d}` over `k[[t]]`. -/
def RestrictScalarsClosedEmbeddingStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] [Module.Finite k K]
    [Algebra.IsSeparable k K] (r : ℕ),
    ∃ α : CommAlgCat.extendScalars (CommRingCat.of k) K ⋙
          grassmannian (k := CommRingCat.of K)
            (GeneralLinear.groupScheme (Fin r) (CommRingCat.of (PowerSeries K))) ⟶
        grassmannian (k := CommRingCat.of k)
          (GeneralLinear.groupScheme (Fin (r * Module.finrank k K))
            (CommRingCat.of (PowerSeries k))),
      IsClosedImmersionOnAffines α

end Langlands.GroupScheme.Loop
