import Langlands.AlgebraicGeometry.IndSchemeTopology
import Langlands.AlgebraicGeometry.IndSchemePresentation.AffineImmersion

/-! # Closed embeddings on field points of ind-schemes -/

universe u v

open CategoryTheory AlgebraicGeometry

namespace Langlands.IndSchemePresentation

/-- A closed immersion on affine tests gives a closed embedding for the
final Zariski topologies on field points, for any presentations. -/
def GeometricClosedEmbeddingStatement : Prop :=
  ∀ {K : Type u} [Field K] {F G : CommAlgCat.{u} K ⥤ Type v} (α : F ⟶ G),
    IsClosedImmersionOnAffines (k := CommRingCat.of K) α →
    ∀ (P : IndSchemePresentation (k := CommRingCat.of K) F)
      (Q : IndSchemePresentation (k := CommRingCat.of K) G),
      letI := P.geometricTopology
      letI := Q.geometricTopology
      _root_.Topology.IsClosedEmbedding (α.app (CommAlgCat.of K K))

end Langlands.IndSchemePresentation
