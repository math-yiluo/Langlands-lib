import Langlands.GroupScheme.Loop.Grassmannian
import Langlands.GroupScheme.GeneralLinear
import Langlands.AlgebraicGeometry.IndSchemePresentation

/-! # Projective stages for the framed general linear Grassmannian -/

universe u

namespace Langlands.GroupScheme.Loop

/-- The GL affine Grassmannian in the framed torsor model is ind-projective. -/
def GLGrassmannianProjectiveStatement : Prop :=
  ∀ (k : Type u) [Field k] (r : ℕ),
    ∃ P : IndSchemePresentation (grassmannian (k := CommRingCat.of k)
      (GeneralLinear.groupScheme (Fin r) (CommRingCat.of (PowerSeries k)))), P.Projective

end Langlands.GroupScheme.Loop
