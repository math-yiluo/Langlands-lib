import Langlands.Ngo.Grassmannian.ReductiveIndProjective
import Langlands.Ngo.Grassmannian.ResidueLinearEmbedding
import Langlands.GroupScheme.Loop.ReductiveLinearEmbeddingProof
import Langlands.GroupScheme.Loop.GLGrassmannianProjectiveProof
import Langlands.AlgebraicGeometry.IndSchemePresentation.ClosedSubfunctorProof

/-! # Ind-projectivity of the affine Grassmannian of a reductive group (Ngô §3.1) -/

universe u

namespace Langlands.Ngo

/-- Ngô, §3.1, p. 39: for a finite extension `K/k` of finite fields and a reductive group `G`
over `K[[t]]`, the functor `A ↦ Gr_G(K ⊗_k A)` on `k`-algebras has a presentation by
projective `k`-schemes with closed transition maps. -/
theorem reductiveGrassmannianIndProjective : ReductiveGrassmannianIndProjectiveStatement.{u} := by
  intro k K _ _ _ _ _ G hG
  obtain ⟨r, α, hα⟩ := GroupScheme.Loop.reductiveLinearClosedEmbedding K G hG
  obtain ⟨β, hβ, -⟩ := exists_residueLinearEmbedding k K G r α
  obtain ⟨P, hP⟩ := GroupScheme.Loop.glGrassmannianProjective k (r * Module.finrank k K)
  obtain ⟨P', -, -, -, hproj, -⟩ := IndSchemePresentation.closedSubfunctorStatement β (hβ hα) P
  exact ⟨P', hproj hP⟩

end Langlands.Ngo
