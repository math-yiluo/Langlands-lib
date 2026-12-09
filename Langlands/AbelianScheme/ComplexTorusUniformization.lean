import Langlands.AbelianScheme.ComplexTorusUniformizationReduction
import Langlands.AbelianScheme.ComplexTorusVarietyReduction
import Langlands.AbelianScheme.ComplexTorusThetaEmbeddingProof
import Langlands.AlgebraicGeometry.PointManifold.ProjectiveSubmanifoldProof
import Langlands.AlgebraicGeometry.PointManifold.ProperHolomorphicMapProof
import Langlands.Analysis.SeveralComplex.HolomorphicAnalyticProof

/-! # Polarized complex tori are uniformized by abelian schemes over `Spec ℂ` -/

set_option autoImplicit false

namespace Langlands.AbelianScheme

/-- Riemann's theorem: every complex torus `ℂ^d / Λ` with an integral Riemann form is
uniformized by an abelian scheme over `Spec ℂ`. The variety form comes from Lefschetz's
theta embedding and Chow's theorem; GAGA for holomorphic maps then makes the group law
algebraic. -/
theorem complexTorusUniformization : ComplexTorusUniformizationStatement :=
  complexTorusUniformization_of_varietyStatement
    (complexTorusVarietyStatement_of_thetaEmbedding complexTorusThetaEmbedding
      Langlands.AlgebraicGeometry.PointManifold.projectiveSubmanifoldAlgebraicity
      Langlands.Analysis.SeveralComplex.holomorphicAnalytic)
    Langlands.AlgebraicGeometry.PointManifold.properHolomorphicMapAlgebraicity

end Langlands.AbelianScheme
