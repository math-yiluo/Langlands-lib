# Character labels at several terminal degrees

For an irreducible label \(\pi\), `Matches.labelDegree` is the cardinality
of the connected simple root set minus the support rank of the restriction
of \(\pi\). The latter makes sense even for an exchanged pair, since
conjugation preserves rank. `Matches.labelExact` obtains the exactness
and upper vanishing conditions for this degree from the rank theorem.

`Matches.assembledLabel` uses `ComponentEuler.LabelTerms` at this degree.
These hypotheses compare the inner and stable outer terms with the label
model, specify the center contribution to its rank and include the
computation of its assigned dual. The rank bound on the nonzero source
lets us project the assembled functor to this terminal quotient. Applying
`assigned_label` identifies the quotient with the selected dual twisted
by the center correction. This uses the outer trace computation of the
terminal complex from AGIKMS §§B.4–B.5 to distinguish extensions.

For an `AssembledComparison` with that same correction,
`AssembledComparison.centerImages` transports a full splitting using
these equivalences for the individual labels. Equal terminal degrees of
different summands are unnecessary. `centerImages_mapTotal` identifies
the resulting action on all full endomorphisms with the comparison's
transport, and `centerImages_total` gives equality on vectors of the
total comparison with the one used for `FullEndomorphisms`.
