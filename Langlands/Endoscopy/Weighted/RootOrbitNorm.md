# The norm sequence for a symmetric root orbit

This gives the inversion-set calculation underlying a quadratic factor
in the change of splitting invariant, as in Kottwitz–Shelstad,
*On splitting invariants and sign conventions in endoscopic transfer*,
§3.4, pp. 7–8.

Take the [embedding coordinates](RootOrbitUnits.md) of a finite root
field $L/F$ in $\Omega$, normal over $F$ and Galois over $L$. A
nonidentity involution $\tau$ of $L/F$ pairs $i$ with $i\tau$. On the
geometric units the map `pairNorm` multiplies the two entries of each
pair. Its target consists of tuples with equal paired entries and its
kernel consists of tuples with reciprocal entries. The fixed points
of the target come from $(L^\times)^\tau$, and the rational norm image
is precisely the image of $y\mapsto y\tau(y)$. Both assertions follow
from the diagonal description of fixed tuples.

A `Gauge` chooses one positive embedding per pair. A well-order on the
embeddings provides such a choice. For a fixed unit $x$ the lift uses
$i(x)$ on the positive half and one on the negative half. This supplies
the [geometric norm sequence](RootNormSequence.md). In `delta_positive`,
the connecting cocycle of $x^{-1}$ has coordinate at positive $i$ equal
to $i(x)$ if $\sigma^{-1}i$ is negative and one otherwise. This follows
by dividing the translated lift by the lift itself.

`pair_inversions` applies [Hilbert 90](RootOrbitHilbert.md) to compute
the pairing of this cocycle, mapped into a torus complex, with a dual
cycle. When the restricted character is nontrivial, the result is the
quadratic character at $x$. Inversion has no effect on this value since
all squares of fixed units are norms.
