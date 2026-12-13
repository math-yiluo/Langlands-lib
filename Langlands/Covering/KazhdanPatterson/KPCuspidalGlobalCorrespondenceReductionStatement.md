# Reduction of the finite-place cuspidal correspondence

`KPCuspidalGlobalCorrespondenceReductionStatement` is the implication
from `KPMeticLocalComponentLiftStatement` and
`KPCuspidalLiftedTraceIdentityStatement` to
`KPCuspidalGlobalCorrespondenceStatement`, all in
`Langlands.KazhdanPatterson`.

This internal statement isolates the final step of the argument for the
cuspidal correspondence. The first premise supplies local character lifts.
The second gives a convergent product character expansion for those lifts,
with the discrete spectrum above the outside data exhausted by the closed
span of the terms. The motivation for the implication is that character
separation should isolate a single summand at every sufficiently large
finite set of places. Enlarging that set then accounts for any finite set
of exceptions to local lifting. The conclusion retains the full hypotheses
and the unitary equivalence conclusion of the global statement.
