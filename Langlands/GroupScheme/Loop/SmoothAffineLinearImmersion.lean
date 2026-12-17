import Langlands.AlgebraicGeometry.IndSchemePresentation.AffineImmersion
import Langlands.GroupScheme.Loop.Grassmannian
import Langlands.GroupScheme.GeneralLinear
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # The affine Grassmannian of a smooth affine group is locally closed in a general linear one -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.Loop

/-- For a field `K` and a smooth affine group scheme `J` over `Spec K[[t]]`, the affine
Grassmannian of `J` on commutative `K`-algebras admits, for some `r`, an immersion on affine tests
into the affine Grassmannian of `GL_r` over `K[[t]]`. -/
def SmoothAffineLinearImmersionStatement : Prop :=
  ∀ (K : Type u) [Field K] (J : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))),
    Smooth J.X.hom → IsAffineHom J.X.hom →
      ∃ (r : ℕ) (α : grassmannian (k := CommRingCat.of K) J ⟶
          grassmannian (k := CommRingCat.of K)
            (GeneralLinear.groupScheme (Fin r) (CommRingCat.of (PowerSeries K)))),
        IsImmersionOnAffines α

end Langlands.GroupScheme.Loop
