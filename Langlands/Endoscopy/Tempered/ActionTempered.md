# Tempered induction with arbitrary general linear blocks

`ActionInput` gives sufficient data for the tempered step of a proper
induction without a self-duality condition on its general linear blocks.
It is an internal reduction using the packet and intertwining conventions
of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations
and co-tempered A-packets*, arXiv:2410.13504v3, §§1.5–1.6 and 1.10.

For a proper induction $p$ choose a normalized parabolic model $P$ and a
[component action](../Classification/ComponentInduction.md) $M$ on the
induced representations. Assume the [mixed tests](../Classification/GeneralStep.md)
for its trace and agreement of the packet table with each marking. At a
fixed residual class require injectivity of the list of irreducible labels,
and require disjoint lists at different classes. The other hypotheses are
preservation of component temperedness by the model and a degree bound of
two in the abelian index-two case.

## From a marking to the packet

`ActionInput.multiplicityFree` pulls two occurrences back along the matching
equivalence of a marking. If the target labels agree, disjointness forces
equal residual labels. Multiplicity one in the residual packet identifies
the residual occurrences. Injectivity in the common list identifies the
two slots. This uses no injectivity of the component characters.

`ActionInput.realization` constructs a decomposition. Its summands, labels
and splittings are indexed by residual class, while the character of a
summand comes from the marking at the particular residual occurrence and
slot. The restriction law for the marking and agreement with the packet
then give the required counts by `ProperInduction.realizes_iff`.

`ActionInput.relations` uses `ComponentInductionStatement` to supply a marking,
its restriction law and the trace identity. The first part of
`GeneralStepStatement` now gives the two character relations, the local
intertwining relation and the determinant action in the even orthogonal case.
The sign condition follows from the exponent-two component group.

## Application at a tempered key

`componentStageOfAction` assumes the two statements above and the lower
degree conclusions. Temperedness descends to the residual parameter, so
`component_smaller` supplies residual multiplicity one. Apply the preceding
results, recover the normalized induction presentation and use
[`proper_tempered`](../Classification/ProperTempered.md) for full-center
temperedness. The degree bound and properness exclude the abelian index-two
exception here, giving component temperedness as well. The action, analytic
tests, agreement, constituent separation and preservation hypotheses remain
inputs to the reduction.
