# Shortening a discrete parameter across the swap

This is a finite step in the comparison of the two packets used in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets*, Proposition 5.1.2 and §§5.2–5.3. It prepares the
order-one use of Theorem C.4.3 (pp. 174–175) on the original tempered side.

`AubertFamily.BaseLabels` requires the base of an occurrence to determine
its Langlands dimension, and the base together with the Arthur length to
classify the block at each key. In `Entry.Shrinks` the selected occurrence
of length greater than two loses two units, with all indices retained.
A selected occurrence of length two is deleted and all surviving lengths
are unchanged.

`Entry.Change.shortening` constructs a `JordanShortening` from such a
change of a discrete source. The image of the embedding in the change is
exactly the specified finite set. Discreteness makes equality to the
selected label equivalent to equality of indices. Thus the shortened label
at each surviving occurrence is exactly its label at the new key. Applying
`BaseLabels` at both keys gives the isomorphism tests and dimension
formulas. Distinct surviving occurrences can have equal new labels.

`Swap.Blocks.originalInclusion` conjugates the retained embedding by the
index equivalences for the two swaps. `originalRow` transports the labels,
missing occurrences, isomorphism tests and dimensions along these same
equivalences. `inclusion_originalRow` proves that returning to the swapped
coordinates recovers the given embedding.

`Entry.Change.derivativeOfSupported` applies `TopPacketDerivative.of_supported`
to this row and then `derivativeOfSwap`. The input identity is for the
projection defined by `originalInclusion`. Source pairing injectivity,
target pairing bijectivity and multiplicity freedom, independence of target
characters, the even orthogonal twist comparison, derivative support and
rank drop remain hypotheses. The separate `CanShorten` hypothesis enforces
the sign criterion, in particular value one for deletion at length two.
The construction supplies the derivative at a given change. Existence of the
new key and the supported identity for actual representations require
further input.
