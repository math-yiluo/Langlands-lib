# Riemann's theorem for complex tori: proof

Module `Langlands.AbelianScheme.ComplexTorusVarietyProof`, namespace
`Langlands.AbelianScheme`.

`Langlands.AbelianScheme.complexTorusVarietyStatement` proves
`Langlands.AbelianScheme.ComplexTorusVarietyStatement` (module
`Langlands.AbelianScheme.ComplexTorusVarietyStatement`). Let `Λ` be a discrete full
`ℤ`-lattice in `Fin d → ℂ` with an integral Riemann form (`ComplexRiemannForm Λ`).
Then there are a scheme `X` over `Spec ℂ`, smooth of relative dimension `d` and
proper, and a `ComplexTorusUniformization X hX Λ`. That is, an analytic local
diffeomorphism `ℂ^d → X(ℂ)` that is surjective and identifies two points exactly
when their difference lies in `Λ`. So the complex torus `ℂ^d / Λ` is the complex
manifold of `X`.

## Lean proof

The theorem applies the reduction
`complexTorusVarietyStatement_of_thetaEmbedding` (module
`Langlands.AbelianScheme.ComplexTorusVarietyReduction`) to its three premises,
each proved in the Library:

- `ComplexTorusThetaEmbeddingStatement`, Lefschetz's embedding of the torus by
  theta functions, written in homogeneous coordinates on `ℂ^d`: the theorem
  `complexTorusThetaEmbedding` (module
  `Langlands.AbelianScheme.ComplexTorusThetaEmbeddingProof`);
- `ProjectiveSubmanifoldAlgebraicityStatement`, Chow's theorem for a compact
  complex manifold with an injective analytic immersion into `ℙ^N(ℂ)`: the
  theorem `Langlands.AlgebraicGeometry.PointManifold.projectiveSubmanifoldAlgebraicity`
  (module `Langlands.AlgebraicGeometry.PointManifold.ProjectiveSubmanifoldProof`);
- `Langlands.Analysis.SeveralComplex.HolomorphicAnalyticStatement`, analyticity
  of holomorphic functions of several complex variables: for an open set `U` and a
  function `f` that is complex differentiable on `U`, the theorem
  `Langlands.Analysis.SeveralComplex.analyticOnNhd_of_differentiableOn` (module
  `Langlands.Analysis.SeveralComplex.DifferentiableAnalytic`) shows that `f` is
  analytic at every point of `U` (`AnalyticOnNhd`). The proof supplies it to the
  reduction as a function of `d`, `U` and `f`.

The reduction maps the torus `Torus Λ` into `ℙ^N(ℂ)` by the theta functions. It
applies Chow's theorem to this injective analytic immersion. The result is a
smooth proper `X` with an analytic diffeomorphism `Torus Λ ≃ X(ℂ)`. Composing it
with the quotient map `ℂ^d → Torus Λ` gives the uniformization.

## Source

The route is the one in J. S. Milne, *Introduction to Shimura Varieties*, in
J. Arthur, D. Ellwood and R. Kottwitz (eds.), *Harmonic Analysis, the Trace
Formula, and Shimura Varieties*, Clay Mathematics Proceedings 4 (2005); literature
ID `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`. Theorem 6.7 (printed
p. 319) says that a polarizable complex torus is projective. Its proof refers to
D. Mumford, *Abelian Varieties*, Chapter I, §3 (theorem of Lefschetz). Milne
concludes by Chow's theorem (Theorem 3.11, printed p. 291).
