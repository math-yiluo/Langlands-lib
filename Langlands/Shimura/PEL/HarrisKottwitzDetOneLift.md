# Lifting a determinant-one Harris realization

Fix the unitary data `D` over a CM extension `F/E`, Harris signature charts
`C` and the rank alternative `hr`, and write `I` for the real places of `E`
and `d` for the distinguished place. The module starts from three objects.
The first is a determinant-one realization `T :
HarrisDetOneRealRepresentation n I d` on the Hilbert space `T.Space`. The
second is an action `π` of `HarrisUnitaryGroup n I d` on `T.Space` by bounded
complex-linear operators. The third is a tuple of integers `k : I → ℤ`. The
hypotheses are that `π` restricts to `T.action` on `HarrisDetOneProduct n d`,
that the scalar circles act through `harrisScalarPowerCharacter k`, and that
`0 < n`. Such an action exists, and is unique, by
`existsUnique_extendHarrisDetOneProductAction`, whenever `T.action` sends each
scalar tuple of `n`-th roots of unity to multiplication by the value of the
power character.

`harrisDetOneLift_unitary` shows that `π` preserves inner products when
`T.action` does. Each scalar circle element contributes a factor of modulus
one, and `harrisDetOneProductRestrict_unitary_iff` gives the conclusion.

`HarrisDetOneRealRepresentation.liftNormOne` assumes in addition that
`T.action` preserves inner products. It builds a realization of the actual
norm-one group in the sense of `NormOneRealRepresentation D C hr`. The
Hilbert space is `T.Space`. The action is `π` composed with the topological
group isomorphism `harrisNormOneMatrixChart D C hr` from the norm-one group to
`HarrisUnitaryGroup n I d`. The fields are proved as follows.

- Continuity comes from `isContinuousRepresentation_harrisDetOneProductRestrict_iff`.
  It applies because the power character is continuous. Composition with the
  chart then preserves continuity.
- Topological irreducibility comes from
  `isTopologicallyIrreducible_harrisDetOneProductRestrict_iff`. It transfers
  along the chart because the chart is bijective.
- Admissibility for the compact subgroup comes from
  `isAdmissible_harrisDetOneProductRestrict_iff` for `harrisUnitaryCompact n I d`.
  The chart carries the norm-one compact subgroup onto `harrisUnitaryCompact
  n I d` by `harrisNormOneMatrixChart_compact`.
- The Lie action uses `finiteVectorSubmodule_harrisDetOneProductRestrict`,
  which identifies the vectors of `π` that are finite under
  `harrisUnitaryCompact n I d` with `T.finitePart`. Transport
  `extendHarrisTracelessLieAction`, with the place scalars `k i`, along that
  identity. The norm-one finite vectors form the same submodule, so the
  result can then be read on them.
- The derivative condition comes from
  `hasDerivAt_extendHarrisDetOneProductAction`. This uses the derivatives
  of `T.action` along the determinant-one exponential curves. Composing with
  the chart and its inverse leaves the orbit unchanged.
- The `(𝔤, K)`-module axioms come from `harrisUnitary_isGKModule_of_exp`. It
  applies because `π` preserves norms and is continuous, with the
  derivative condition above. `isGKModule_of_equiv` then transfers the axioms
  to the norm-one finite vectors.

`HarrisDetOneRealRepresentation.liftNormOne_finitePart` records that the
finite part of the lifted realization is `T.finitePart`.

`HarrisDetOneRealRepresentation.liftNormOne_commonCharacter_iff` compares
infinitesimal characters. Let `ξ` be a Lie action of the Harris unitary Lie
algebra on a complex vector space, with each scalar direction
`harrisScalarLieDirection i` acting as `k i` times the identity. Then `ξ` and
the Lie action of the lifted realization have a common infinitesimal character
exactly when `ξ` composed with `harrisTracelessLieInclusion` and `T.lie` have
one. The proof removes the two linear conjugations with
`commonCharacter_conj_iff`. It then applies
`hasCommonInfinitesimalCharacter_extendHarrisTracelessLieAction_iff`, which
uses `0 < n`.
