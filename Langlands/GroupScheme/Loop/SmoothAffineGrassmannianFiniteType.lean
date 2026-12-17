import Langlands.AlgebraicGeometry.IndSchemePresentation
import Langlands.GroupScheme.Loop.Grassmannian
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # The affine Grassmannian of a smooth affine group over a field is of ind-finite type -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.Loop

/-- For a field `k` and a smooth affine group scheme `J` over `Spec k[[t]]`, the affine
Grassmannian of `J` on commutative `k`-algebras (`J`-torsors on the disc `Spec A[[t]]` with a
section over the punctured disc) has a presentation by schemes of finite type over `k` with
closed immersions as transitions. -/
def SmoothAffineGrassmannianFiniteTypeStatement : Prop :=
  ∀ (k : Type u) [Field k] (J : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))),
    Smooth J.X.hom → IsAffineHom J.X.hom →
      ∃ P : IndSchemePresentation (grassmannian (k := CommRingCat.of k) J), P.FiniteType

end Langlands.GroupScheme.Loop
