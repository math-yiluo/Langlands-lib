import Langlands.AbelianScheme.ComplexTorusVarietyReduction
import Langlands.AbelianScheme.ComplexTorusThetaEmbeddingProof
import Langlands.AlgebraicGeometry.PointManifold.ProjectiveSubmanifoldProof
import Langlands.Analysis.SeveralComplex.DifferentiableAnalytic

/-! # Riemann's theorem for complex tori: a polarized complex torus is a smooth proper variety

`complexTorusVarietyStatement` proves `ComplexTorusVarietyStatement` by combining Lefschetz's
theta embedding (`complexTorusThetaEmbedding`), Chow's theorem for compact complex submanifolds
of projective space (`projectiveSubmanifoldAlgebraicity`) and the analyticity of holomorphic
functions of several complex variables (`analyticOnNhd_of_differentiableOn`) through the
reduction `complexTorusVarietyStatement_of_thetaEmbedding`. -/

namespace Langlands.AbelianScheme

/-- A complex torus `ℂ^d / Λ` whose lattice carries an integral Riemann form is the complex
manifold of a smooth proper scheme over `Spec ℂ` of relative dimension `d`. -/
theorem complexTorusVarietyStatement : ComplexTorusVarietyStatement :=
  complexTorusVarietyStatement_of_thetaEmbedding complexTorusThetaEmbedding
    Langlands.AlgebraicGeometry.PointManifold.projectiveSubmanifoldAlgebraicity
    (fun _ _ _ hU hf => Langlands.Analysis.SeveralComplex.analyticOnNhd_of_differentiableOn hU hf)

end Langlands.AbelianScheme
