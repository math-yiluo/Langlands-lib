# Restriction of the signed terminal operator model on a fixed support

In the index-two setting of AGIKMS, Appendix B, fix a degree $k$ for the
terminal quotient of §§B.4–B.5. Let $Q$ be an ambient full subcategory of
connected representations with a functor $J$, and $S$ a full subcategory
of $Q$ on which the ordinary terminal functor is naturally identified with
$J$ after forgetting to smooth representations. This allows the comparison
to be available on a single support while the operator model is defined
using a larger category such as the finite length category.

`ofTerminal` takes a source $A$ restricting into $S$, a target $X$ restricting
into $Q$, and a full-group isomorphism $e$ from the signed terminal object of
$A$ to $X$. For example, `Parabolic.oppositePair` provides such an isomorphism
from the connected comparison on a first summand in the exchanged case of
B.3.2(2b). The connected identification is the composite of
`TerminalData.restriction` with the given natural isomorphism on $S$.
The target character is trivial.

`ofTerminal_natural` applies naturality on $S$ to the restriction of an
arbitrary full-group intertwiner. Restriction of the signed terminal action
uses the identity on vectors, so this gives the required square directly.
There is no condition that the intertwiner preserve a chosen summand.
`terminalModel` consequently transports the designated invertible operator
and all endomorphisms using the same $e$. If $Q$ is stable under retracts,
`terminalModel_fullEndomorphisms` gives the full endomorphism property by
`TerminalOperatorModel.fullEndomorphisms`. The comparison $e$ and the
identification on $S$ are hypotheses of this construction.
