import Langlands.GroupScheme.Loop.RestrictScalarsEmbeddingProof
import Langlands.AlgebraicGeometry.IndSchemePresentation.AffineImmersionComp
import Langlands.AlgebraicGeometry.IndSchemePresentation.AffineImmersionExtendScalars

/-! # Linear embeddings of residue-extension affine Grassmannians -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Ngo

/-- Let `K/k` be a finite separable field extension, `G` a group scheme over `K[[t]]` and
`α : Gr_G ⟶ Gr_{GL_r}` a map of affine Grassmannians on `K`-algebras. Then the functor
`A ↦ Gr_G(K ⊗_k A)` on `k`-algebras maps to the affine Grassmannian of `GL_{r·[K:k]}`
over `k[[t]]` by a map that is a closed immersion on affine tests when `α` is one, and an
immersion on affine tests when `α` is one. -/
theorem exists_residueLinearEmbedding (k K : Type u) [Field k] [Field K] [Algebra k K]
    [Module.Finite k K] [Algebra.IsSeparable k K]
    (G : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))) (r : ℕ)
    (α : GroupScheme.Loop.grassmannian (k := CommRingCat.of K) G ⟶
      GroupScheme.Loop.grassmannian (k := CommRingCat.of K)
        (GroupScheme.GeneralLinear.groupScheme (Fin r) (CommRingCat.of (PowerSeries K)))) :
    ∃ β : CommAlgCat.extendScalars (CommRingCat.of k) K ⋙
          GroupScheme.Loop.grassmannian (k := CommRingCat.of K) G ⟶
        GroupScheme.Loop.grassmannian (k := CommRingCat.of k)
          (GroupScheme.GeneralLinear.groupScheme (Fin (r * Module.finrank k K))
            (CommRingCat.of (PowerSeries k))),
      (IsClosedImmersionOnAffines α → IsClosedImmersionOnAffines β) ∧
      (IsImmersionOnAffines α → IsImmersionOnAffines β) := by
  obtain ⟨γ, hγ⟩ := GroupScheme.Loop.restrictScalarsClosedEmbedding k K r
  refine ⟨Functor.whiskerLeft (CommAlgCat.extendScalars (CommRingCat.of k) K) α ≫ γ,
    fun hα => affineImmersionComp.2.1 _ _ ((affineImmersionExtendScalars k K α).1 hα) hγ,
    fun hα => affineImmersionComp.2.2 _ _ ((affineImmersionExtendScalars k K α).2 hα) hγ⟩

end Langlands.Ngo
