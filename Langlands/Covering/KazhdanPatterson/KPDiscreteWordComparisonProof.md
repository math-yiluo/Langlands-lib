# From word expansions to the discrete square comparison

`kpDiscreteWordComparison` applies `kpOrdinaryFibre` to obtain the
common linear spectrum and a way to group the ordinary expansion at the
reference system. This retains the total weight, with all multiplicities.

Choose a realization of each positive trace factor on the disjoint union
of both index sets. Apply `kpDiscreteManifoldMomentReduction` with these
actions, the combined real labels and the given phases. For each triple
of tests and label, group the ordinary expansion and apply
`kpSignedPacketMoment` using the specified first injection and the left
injection on the grouped ordinary side. The positive weights follow
from the prescribed first traces. The ordinary weights acquire a minus
sign from subtraction, including when the label differs and the weight
is zero. These are exactly the signed moments required by the manifold
reduction.
