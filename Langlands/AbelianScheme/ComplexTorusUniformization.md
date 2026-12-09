# Polarized complex tori are uniformized by abelian schemes: proof

Module `Langlands.AbelianScheme.ComplexTorusUniformization`, namespace
`Langlands.AbelianScheme`. The theorem

* `complexTorusUniformization : ComplexTorusUniformizationStatement`

proves the proposition
[ComplexTorusUniformizationStatement](ComplexTorusUniformizationStatement.md). Let `Λ` be a
discrete full `ℤ`-lattice in `Fin d → ℂ` with an integral Riemann form
(`ComplexRiemannForm Λ`). Then there are an abelian scheme `A` over `Spec ℂ` and an
additive map `ψ : (Fin d → ℂ) →+ ComplexPoints A` with these properties: `ψ` is continuous
for `complexPointTopology A` and surjective, `ψ x = 0` exactly when `x ∈ Λ`, and every
regular function on an open subscheme of `A` is complex analytic along `ψ`, read through
`complexLocalValue`.

## Proof

The proof composes four theorems of the Library with two reductions. No new argument is
needed.

1. `complexTorusVarietyStatement_of_thetaEmbedding` of the module
   [ComplexTorusVarietyReduction](ComplexTorusVarietyReduction.md) derives
   `ComplexTorusVarietyStatement` from three hypotheses. Each is discharged by a Library
   theorem:
   - `complexTorusThetaEmbedding : ComplexTorusThetaEmbeddingStatement`
     ([ComplexTorusThetaEmbeddingProof](ComplexTorusThetaEmbeddingProof.md)), Lefschetz's
     embedding of the torus by theta functions;
   - `Langlands.AlgebraicGeometry.PointManifold.projectiveSubmanifoldAlgebraicity :
     ProjectiveSubmanifoldAlgebraicityStatement`
     ([ProjectiveSubmanifoldProof](../AlgebraicGeometry/PointManifold/ProjectiveSubmanifoldProof.md)),
     Chow's theorem for compact complex submanifolds of projective space;
   - `Langlands.Analysis.SeveralComplex.holomorphicAnalytic : HolomorphicAnalyticStatement`
     ([HolomorphicAnalyticProof](../Analysis/SeveralComplex/HolomorphicAnalyticProof.md)),
     analyticity of holomorphic functions of several complex variables.

   The result is the variety form of Riemann's theorem. It gives a smooth proper scheme `X`
   of relative dimension `d` over `Spec ℂ` and a surjective analytic local diffeomorphism
   `u` from `Fin d → ℂ` onto the complex points of `X`, with `u x = u y ↔ x - y ∈ Λ`.
2. `Langlands.AlgebraicGeometry.PointManifold.properHolomorphicMapAlgebraicity :
   ProperHolomorphicMapAlgebraicityStatement`
   ([ProperHolomorphicMapProof](../AlgebraicGeometry/PointManifold/ProperHolomorphicMapProof.md))
   is GAGA for morphisms: a holomorphic map between the complex points of smooth proper
   complex schemes comes from a morphism over `Spec ℂ`.
3. `complexTorusUniformization_of_varietyStatement` of the module
   [ComplexTorusUniformizationReduction](ComplexTorusUniformizationReduction.md) takes the
   variety form (step 1) and GAGA for morphisms (step 2) and proves
   `ComplexTorusUniformizationStatement`. It makes the addition and negation of the torus
   algebraic, giving an abelian scheme structure on `X`. It then takes `ψ` to be `u`, read
   in the group of complex points.

The theorem uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Source

This is Riemann's theorem in the form of J. S. Milne, *Introduction to Shimura Varieties*,
in J. Arthur, D. Ellwood and R. Kottwitz (eds.), *Harmonic Analysis, the Trace Formula, and
Shimura Varieties*, Clay Mathematics Proceedings 4 (2005); literature ID
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`. Theorem 6.7 (printed p. 319,
PDF p. 331) and the remark after it state that a polarizable complex torus is a projective
algebraic variety. That remark uses Chow's theorem, Theorem 3.11 (printed p. 291). The
theta-function embedding is the Theorem of Lefschetz in D. Mumford, *Abelian Varieties*,
Chapter I, §3. Here the group law is made algebraic by GAGA for morphisms (step 2), in the
form proved by `properHolomorphicMapAlgebraicity`.
