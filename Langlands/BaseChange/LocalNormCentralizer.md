# Topological centralizers of local norm pairs

## Scope

Throughout, `F` is a field, `E` a commutative `F`-algebra and `σ` an
`F`-algebra automorphism of `E`. The centralizer comparison is a statement
about finite cyclic coefficient algebras. It is not valid for an arbitrary
finite topological algebra.

## Coefficient extension as an embedding

`isEmbedding_algebraMap_of_isModuleTopology` and
`isEmbedding_baseChange_of_isModuleTopology` assume that `F` is a
topological field and that `E` is a nontrivial topological ring carrying
the module topology over `F`. Then `F → E` and `GL_n(F) → GL_n(E)` are
topological embeddings, because an `F`-linear left inverse of `F → E` is
continuous for the module topology. Nontriviality is needed: for the zero
algebra the map `GL_1(F) → GL_1(E)` has trivial target.

## The centralizer identification

`normCentralizerEquivOfEmbedding` takes the following inputs.

- The cyclic algebra hypothesis `IsCyclicAlgebra σ l`: `E` is a finite
  reduced `F`-algebra of dimension `l`, `σ` has order `l`, and the elements
  of `E` fixed by `σ` are those of `F`.
- A regular semisimple `γ` in `GL_n(F)` and an association witness `x` in
  `GL_n(E)` with `x⁻¹ N(δ) x = γ_E`.
- The assumption that coefficient extension `GL_n(F) → GL_n(E)` is a
  topological embedding.

Its conclusion identifies the ordinary centralizer of `γ` with the twisted
centralizer of `δ` as topological groups. The forward map sends `t` to
`x t_E x⁻¹`. The proof twisted-conjugates `δ` by `x` so that its norm is
`γ_E`, using `σ ^ l = 1`. Both the adjusted point and its twisted
centralizer commute with `γ_E`. The regular centralizer over the finite
reduced coefficient algebra is commutative, so the twisted centralizer
equation reduces to invariance of the coefficients under `σ`. The cyclicity
hypothesis identifies the subalgebra of `E` fixed by `σ` with `F`, so the
invariant matrices descend to `GL_n(F)`; this gives surjectivity. The
forward map is a topological embedding because coefficient extension is
one.

The fixed-subalgebra condition cannot be dropped. For `F = ℝ`, `E = ℂ`,
`σ = id`, `l = n = 1` and `δ = γ = 1`, the association equation and regular
semisimplicity hold and coefficient extension is a topological embedding,
but the two centralizers are `ℝˣ` and `ℂˣ`, which are not homeomorphic.

In the applications the embedding hypothesis comes from
`isEmbedding_baseChange_of_isModuleTopology`: the coefficient algebra is
nontrivial and carries the module topology.

## Transport and local matching

`localCentralizerEquiv` uses the inverse map in supplied group coordinates
`X ≃ GL_n(E)` and `Y ≃ GL_n(F)`, under the same cyclicity, regularity and
embedding hypotheses. The quotient homeomorphisms push forward compatible
measures and preserve the orbit integrals.
`twistedOrbitalIntegral_eq_of_concordant`, again under those hypotheses,
then uses the matching clause of `AreConcordant`, with the centralizer
measure on the ordinary side obtained by pushforward. The algebra is
derived from `NormCentralizer`, and the measure comparison implements the
associated-measure convention of Henniart–Lemaire, I.2.5, which is stated
there for cyclic algebras. [Norm centralizers](NormCentralizer.md)
