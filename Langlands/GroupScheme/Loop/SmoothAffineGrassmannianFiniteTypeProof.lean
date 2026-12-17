import Langlands.GroupScheme.Loop.SmoothAffineGrassmannianFiniteType
import Langlands.GroupScheme.Loop.SmoothAffineLinearImmersionProof
import Langlands.GroupScheme.Loop.GLGrassmannianProjectiveProof
import Langlands.AlgebraicGeometry.IndSchemePresentation.ImmersionSubfunctorProof
import Langlands.AlgebraicGeometry.IndSchemePresentation.ProjectiveFiniteType

/-! # The affine Grassmannian of a smooth affine group over a field is of ind-finite type -/

universe u

namespace Langlands.GroupScheme.Loop

/-- Over any field `k`, the affine Grassmannian of a smooth affine group scheme over `k[[t]]`
has a presentation by schemes of finite type over `k` with closed immersions as transitions. -/
theorem smoothAffineGrassmannianFiniteType : SmoothAffineGrassmannianFiniteTypeStatement.{u} := by
  intro k _ J hs ha
  obtain ⟨r, α, hα⟩ := smoothAffineLinearImmersion k J hs ha
  obtain ⟨P, hP⟩ := glGrassmannianProjective k r
  obtain ⟨P', -, -, -, hfin⟩ :=
    IndSchemePresentation.immersionSubfunctorStatement α hα P hP.finiteType
  exact ⟨P', hfin⟩

end Langlands.GroupScheme.Loop
