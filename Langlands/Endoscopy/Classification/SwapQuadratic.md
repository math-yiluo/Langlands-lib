# Quadratic Weil labels for an Aubert family

The occurrence calculation in Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, Proposition 5.1.2 and §§5.2–5.3, requires compatible names for
irreducible Weil representations through changes of the parameter. This
module specializes the construction in `SwapLabels` to the quadratic case.
It concerns the block data used in the sign calculation.

`QuadraticRows` fixes the duality on the packet table, the swaps and Weil
decompositions through a given degree bound, equality of the field and
catalog Arthur classes, and trivial Deligne action on the co-tempered rows.
`family` and `bases` use the quadratic infinitesimal classes and the bases
of the good weight strings. `labels` uses the identity embedding. Restricting
the given and chosen matrices away from the Arthur factor gives the same
singleton support by `WeilArthurBlock.baseSupport_eq`. This also identifies
the base of an even string. For a paired summand the equality of Arthur
classes already identifies the infinitesimal multisets.

`ofFields` constructs the decompositions when the field action comes from
the chosen quadratic lift. On good blocks `weilBlock` gives irreducibility
and `weil_parity` gives the invariant form. For each remaining pair the
hypothesis compares the constituent multisets after setting the Arthur
argument to one, using conjugate duality. The tensor formula gives exactly
as many copies of one irreducible class as the Arthur length. Cardinality
recovers the common length, and membership recovers the conjugate-dual
class because the length is positive. Equality in the representation
quotient then supplies the required equivalence. No assertion about the
existence of the catalog, the swaps or the paired comparison is needed for
these deductions beyond the indicated hypotheses.
