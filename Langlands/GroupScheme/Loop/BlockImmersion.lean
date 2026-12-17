import Langlands.GroupScheme.Loop.ReductiveLinearEmbeddingProof
import Langlands.GroupScheme.Reductive.GeneralLinearIsReductiveProof
import Langlands.GroupScheme.Reductive.RelativeProducts
import Langlands.GroupScheme.Torus.SplitReductiveProof

/-! # The Grassmannian of the product of a general linear group and a split torus of rank one -/

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory

namespace Langlands.GroupScheme.Loop

/-- Reductivity of the ambient group used to realize a character graph. -/
theorem blockReductive (R : CommRingCat.{u}) (n : ℕ) :
    IsReductive (GeneralLinear.groupScheme (Fin n) R ⊗ (Gm (Spec R)).toGrp) :=
  (GeneralLinear.isReductiveStatement (Fin n) R).tensor isSplitTorus_gm.isReductive

/-- The Grassmannian of `GL_n × G_m` admits a closed immersion into a general linear Grassmannian. -/
theorem blockImmersion (K : Type u) [Field K] (n : ℕ) :
    ∃ (r : ℕ) (α : grassmannian (k := CommRingCat.of K)
        (GeneralLinear.groupScheme (Fin n) (CommRingCat.of (PowerSeries K)) ⊗
          (Gm (Spec (CommRingCat.of (PowerSeries K)))).toGrp) ⟶
        grassmannian (k := CommRingCat.of K)
          (GeneralLinear.groupScheme (Fin r) (CommRingCat.of (PowerSeries K)))),
      IsClosedImmersionOnAffines α := by
  obtain ⟨r, α, hα⟩ := reductiveLinearClosedEmbedding K _
    (blockReductive (CommRingCat.of (PowerSeries K)) n)
  exact ⟨r, α, hα⟩

end Langlands.GroupScheme.Loop
