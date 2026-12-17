import Langlands.Ngo.Grassmannian.SmoothAffineIndFiniteType
import Langlands.Ngo.Grassmannian.ResidueLinearEmbedding
import Langlands.GroupScheme.Loop.SmoothAffineLinearImmersionProof
import Langlands.GroupScheme.Loop.GLGrassmannianProjectiveProof
import Langlands.AlgebraicGeometry.IndSchemePresentation.ImmersionSubfunctorProof
import Langlands.AlgebraicGeometry.IndSchemePresentation.ProjectiveFiniteType

/-! # Ind-finite type of the local Picard functor of a smooth affine group (Ngô §3.3) -/

universe u

namespace Langlands.Ngo

/-- For a finite extension `K/k` of finite fields and a smooth affine group scheme `J` over
`K[[t]]`, the functor `A ↦ Gr_J(K ⊗_k A)` has a presentation by finite type `k`-schemes
with closed immersions as transition maps. For `J = J_a` this applies to the underlying
functor of sets of Ngô's local Picard functor (§3.3, pp. 41–42). -/
theorem smoothAffineGrassmannianIndFiniteType :
    SmoothAffineGrassmannianIndFiniteTypeStatement.{u} := by
  intro k K _ _ _ _ _ J hs ha
  obtain ⟨r, α, hα⟩ := GroupScheme.Loop.smoothAffineLinearImmersion K J hs ha
  obtain ⟨β, -, hβ⟩ := exists_residueLinearEmbedding k K J r α
  obtain ⟨P, hP⟩ := GroupScheme.Loop.glGrassmannianProjective k (r * Module.finrank k K)
  obtain ⟨P', -, -, -, hfin⟩ :=
    IndSchemePresentation.immersionSubfunctorStatement β (hβ hα) P hP.finiteType
  exact ⟨P', hfin⟩

end Langlands.Ngo
