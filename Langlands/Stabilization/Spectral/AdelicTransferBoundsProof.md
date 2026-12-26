# Support bounds from local transfer

`adelicTransferBounds` proves `AdelicTransferBoundsStatement`. The argument
implements the finiteness step of Mœglin and Waldspurger, *Stabilisation de
la formule des traces tordue*, volume II, X.5.7, p. 1216, under the local
transfer hypotheses in `AdelicTransferRows`.

Two admissible levels for an index give the same block coefficient by
comparison with their union. For a nonzero local coefficient, the source
labels determine the target labels by uniqueness of the specialized central
character and of the spherical transfer. The target representation also
has a unique spherical label at this level. Thus the two tests for keeping
the coefficient agree. This gives the projection formula term by term,
including the case of a ramified target index, with no exchange of sums.

Fix a target infinitesimal character and displayed types. The local bounds
supply source types and a compact open subgroup. The source imaginary size
is bounded by the preimage bound applied to the maximum of one and the
target imaginary size. Condition (iii) now gives a finite set of source
label pairs. For each pair, condition (iv) gives a finite set of source
indices on the source displayed types. Their local columns are finite.
Taking unions over these two finite sets proves finiteness of all contributing
pairs of source labels and target indices on the chosen types.

A nonzero total coefficient requires some nonzero local coefficient. If a
level of unramifiedness is specified, coherence lets us find the witness
there. Conditions (i) and (ii) follow from source witnesses by Hermitian
compatibility and the real image bound. For (iii) use the specified level,
the source type and subgroup controls and the imaginary preimage bound.
Each source label pair gives at most one target pair. For (iv) project the
finite set of contributing pairs to its target indices. Finally, at fixed
global types `adelicTypeLevel` gives a single level of unramifiedness for
all visible indices. Restrict both types to the displayed compact by
restricting the intertwining maps and apply the same finite set argument.
