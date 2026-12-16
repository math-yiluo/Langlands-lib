import Langlands.AlgebraicGeometry.IndSchemePresentation
import Langlands.Algebra.Category.CommAlgCatExtendScalars
import Langlands.GroupScheme.Loop.Grassmannian
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Ind-finiteness of the affine Grassmannian of a smooth affine group on a disc -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Ngo

/-- Ngô §3.3, pp. 41–42, for an arbitrary smooth affine group scheme on the disc: for a finite
field `k`, a finite extension `K` of `k` and a smooth affine group scheme `J` over
`Spec K[[t]]`, the functor sending a commutative `k`-algebra `A` to the isomorphism classes of
`J`-torsors on `Spec (K ⊗[k] A)[[t]]` with a section over the punctured disc has a presentation
by schemes of finite type over `k` with closed immersions as transitions. -/
def SmoothAffineGrassmannianIndFiniteTypeStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Finite k] [Field K] [Algebra k K] [Module.Finite k K]
    (J : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))),
    Smooth J.X.hom → IsAffineHom J.X.hom →
      ∃ P : IndSchemePresentation
          (CommAlgCat.extendScalars (CommRingCat.of k) K ⋙
            GroupScheme.Loop.grassmannian (k := CommRingCat.of K) J),
        P.FiniteType

end Langlands.Ngo
