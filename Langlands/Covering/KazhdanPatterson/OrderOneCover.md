# Ordinary smooth representations in degree one

For \(n=1\) the coefficient group \(\mu_1(F)\) has one element.
`orderOneCoverEquiv` identifies the cocycle extension with
\(\mathrm{GL}_r(F)\) by projection as a topological group.
The field \(F\) has instances `Field`, `ValuativeRel`,
`TopologicalSpace` and `IsNonarchimedeanLocalField`. The
construction takes any rank \(r\), any central cocycle `σ`
on \(\mathrm{GL}_r(F)\) with coefficients `rootsOfUnity 1 F`,
and `D : LocalSplitData (projection σ)`. The topology on the
extension is `D.topology`.

Two elements of the extension with the same projection have
the same right coordinate. Their left coordinates agree by
subsingleton elimination. The projection is therefore
injective, and the cocycle section proves surjectivity.
`D.continuous_projection` and `D.isOpenMap_projection` make the
resulting group isomorphism a homeomorphism.

For a faithful coefficient character `ε` of \(\mu_1(F)\),
`orderOneToLinear` transports a genuine smooth representation
to the linear group by pulling back along the inverse projection.
`orderOneFromLinear` pulls back an ordinary smooth representation
along the projection, whose coefficient action is automatically
genuine. Both are functorial on the actual intertwining maps.
The field and representation-carrier universes are independent.
`orderOneLinearRoundTrip` and `orderOneGenuineRoundTrip` give
isomorphisms from the two transported objects to the originals,
using the identity on the carrier and the two inverse laws of
the projection equivalence.

`isKPWeaklyEquivalent_one_iff` reduces the relation of
Definition 4.2 to isomorphism in the genuine category. The
character of \(F^\times\) witnessing weak equivalence satisfies
\(\chi(x)^1=1\) at each \(x\), hence its determinant twist is
the identity up to the carrier-preserving isomorphism. The
reverse implication uses the trivial character as the witness.
These comparisons supply the degree-one representation interface
for matching the covered and linear segment theories.

## Source

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087.
See §4.1 for the cocycle extension, pp. 1061–1062 (PDF pp. 21–22),
and for the coefficient action and Definition 4.2, p. 1063
(PDF p. 23). The degree-one comparisons follow by specializing
their coefficient group and their allowed determinant twists to
order one. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
