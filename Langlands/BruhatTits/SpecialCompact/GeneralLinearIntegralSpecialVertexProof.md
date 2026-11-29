# The standard integral compact in a valid diagonal building assignment

`generalLinearIntegralSpecialVertex` proves
`GeneralLinearIntegralSpecialVertexStatement`.
[Statement](GeneralLinearIntegralSpecialVertexStatement.md)

## Route of the proof

`generalLinearSourceCompactGeometry` gives, for the diagonal torus of
\(\mathrm{GL}_N\), a centralizer datum `C`, apartment data `D` satisfying
the apartment axioms on `C` (in particular omega compatibility, axiom V 6)
and a special vertex `x` of `D` whose special compact subgroup is the group
of integral points \(\mathrm{GL}_N(\mathcal O_F)\) of the standard model.
It also proves that the diagonal torus is a maximal split torus.

`bruhatTitsAvailability` gives a valid Bruhat–Tits building assignment.
`validAssignmentTorusRebasing` replaces it by a valid assignment whose data
for \(\mathrm{GL}_N\) have exactly the split diagonal torus as base torus
and the diagonal inclusion as base inclusion. These are the two torus
equalities of the statement.

The private lemma `specialVertex_of_compatibleApartment` transports the
vertex. It decomposes the base valuation building data of the valid
assignment into its centralizer datum, its apartment and its omega
compatibility, and substitutes the two torus equalities. The two apartments
may present the torus centralizer by different centralizer data, so the
proof converts the omega compatibility of `D` to the centralizer datum of
the valid assignment with `IsOmegaCompatible.of_centralizerDatum`. Then
`omegaCompatibleApartmentUniqueness` (a bundled form of Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach*, Proposition 6.2.6) identifies `D` with
the apartment of the valid assignment. After this identification `x` is a
special vertex of that apartment, with the same special compact subgroup.

The theorem combines these facts: the special compact subgroup at `x` in
the valid assignment equals that of `D` at `x`, which is the group of
integral points of the standard model. This is the compact used to
specialize Renard V.5.1–V.5.2 to the standard general linear model.
