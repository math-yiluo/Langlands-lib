# A finite splitting field and regular cocharacters for a quasi-split group

Let $G$ be an affine group scheme locally of finite type over a field $k$.
Assume that $G$ is quasi-split, which includes connected reductivity.
`QuasiSplitBasedCellStatement` asks for a finite Galois extension $L/k$ and
pinning data for $G_L$ with the following properties.

* The underlying torus $T$ is defined and maximal over $k$ and splits over $L$.
* The ordinary Galois action on the root datum preserves the chosen base.
  No invariance of the individual pinning vectors is required.
* For every $k$-cocharacter of $T$ pairing nontrivially with every root over
  $L$, the dynamic parabolic of the composite into $G$ is represented by
  a geometric Borel subgroup over $k$.

The statement combines the construction of a positive system from a rational
Borel in `StarActionQuasiSplitProof` with the regular cocharacter criterion
from `GeometricBorelOppositeCocharacter`. Working over a finite splitting
field permits the use of Galois orbits of fundamental weights for the
coordinates of a simply connected group's torus. The regularity condition
applies equally to a cocharacter and its negative.
