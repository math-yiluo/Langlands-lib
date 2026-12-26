# Operators and assigned summands across ranks

The component comparison in AGIKMS Appendix B, §§B.2–B.5, involves
both the connected dual and a choice of extension. This module derives
operator and image results from `Matches.assembledRestriction` using
`TerminalOperatorModel` and the assignment tests in `RationalSummandAssignment`.

`AssembledComparison` specifies a source whose restriction has finite
length, a smooth character $\chi$ trivial on the index-two subgroup and
a full isomorphism from the assembled dual to the twist by $\chi$ of
the chosen target. `changeModels` transports this datum through
isomorphisms of the source and target. On restriction the character
is trivial, so the ordinary Aubert comparison proves finite length of
the target restriction. Use the restriction isomorphism as the
identification in `operator` and the given full isomorphism as its
total comparison.

For comparisons with the same character, `natural` evaluates the
naturality of the restriction isomorphism on an arbitrary full map.
`restrict_transport` then identifies its connected transport with the
restriction of the full transport. For endomorphisms, applying
`TerminalOperatorModel.fullEndomorphisms` with faithfulness of the
connected Aubert action gives `fullEndomorphisms` on the resulting
`AubertModel` for the specified operators and auxiliary functor.

For each irreducible summand label, `Matches.assembledAssignment` uses
the assignment test of `RationalSummandAssignment` at the rank of that
label's restriction. The two alternatives are an exchanged dual, or
connected duality with irreducible target restriction, the computation
of the assigned dual and the outside character test with admissibility.
The rank lies within the root cardinality bound since exceeding it
would force the irreducible model to be zero. Thus `assembledPart` can
compose the pure-rank evaluation with the assigned equivalence.

Given the actual source summands, their model identifications, the
dual label equalities and these assignment tests for a common $\chi$,
`images` applies `DualImages.ofCommonCharacter` to the assembled
functor. `images_mapTotal` and `images_total` identify the transport
of every endomorphism and the total comparison on vectors with those
of the same operator model. The common twist cancels in transport,
while its value remains relevant to the assignment test on each label.
