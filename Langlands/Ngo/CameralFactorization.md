# The regular centralizer and the root conditions

`CameralFactorizationStatement` states the split form on affine tests of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 2.4.7
(pp. 36–37). It uses the same good characteristic, split pinning,
adjoint action, characteristic map and Kostant section as
`CameralComparisonStatement`. For every comparison $j:J\to J^1$
normalized by conjugation on the regular semisimple locus, there must
exist an isomorphism $e:J\to J'$ whose composite with the inclusion is
$j$. Existence of $j$ belongs to `CameralComparisonStatement`.

The functor $J'$ is `Cameral.rootFunctor`. On each affine test the
subgroup consists of equivariant torus points satisfying Definition
2.4.5 (p. 35), by `Cameral.mem_rootPoints_iff`. The equality of natural
transformations fixes the comparison on the entire base, including the
discriminant.

The file proves a general criterion for this factorization.
`Cameral.inclusion_cancel` gives uniqueness by injectivity of the
subgroup inclusion. `Cameral.factor` restricts each homomorphism to the
subgroup when its values lie there. Naturality follows after forgetting
the membership proofs. `Cameral.factor_iso_iff` shows that an isomorphism
as above exists exactly when every component is injective with image
the specified subgroup. The forward implication uses bijectivity of the
components of the isomorphism. Conversely the restricted maps are
bijective, so the natural transformation is invertible. This criterion
requires all test algebras. The file does not prove that it holds for
the regular centralizer.
