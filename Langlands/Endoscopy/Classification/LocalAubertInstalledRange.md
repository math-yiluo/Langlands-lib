# The two induction hypotheses on one installed atlas

This is a conditional application of the Aubert character calculation
in AGIKMS §5.4, Theorem 5.4.1 (pp. 102–103), to the character part
of Theorem 1.10.5(1) (§1.10). It uses the distinct ranges of Hypotheses
5.1.1 (p. 97) and 1.10.4 (p. 32).

The starting local system, the family of Aubert rows and the operators
on its extension are fixed throughout. The original transfer table at
the given group is presented by an orbital atlas. Extending that atlas
identifies its transfer table with the transfer of the installed system.
`DegreeData` requires geometric duality, the rank condition at zero and,
in positive degree, the endpoint ranks, star identity and the virtual
and test comparisons in `PositiveComparisons`. These are inputs to the
application.

## Hypothesis 5.1.1

`installed511` transports the tempered hypothesis on the original
system to the extension. This includes all groups through the current
degree, hence also the swapped packet. Applying `at_degree` proves
the prescription, the two character identities in both normalizations
and multiplicity freedom of the installed packet, including on the
tempered overlap.

## Hypothesis 1.10.4

`installed1104` proves the two character identities in both
normalizations. It requires `DegreeData` only away from the tempered
locus. A tempered target already has its identities by the hypothesis
for this group. All factors of that tempered parameter are tempered,
so installation preserves the identities. For a non-tempered target,
`smaller_characters` transports the strictly smaller character inputs.
Every tempered side needed by `at_degree_characters` has degree at most
the ambient degree minus two. Thus the proof uses no tempered character
input for other groups of the same degree.

In the non-tempered branch the proof also gives the prescription and
transfers multiplicity freedom from the original swapped packet if
available. The character conclusions are independent of that last
condition. The proof never uses the intertwining part of the smaller
relations. The identification of the Aubert prescription on the
tempered overlap belongs to `installed511`.
