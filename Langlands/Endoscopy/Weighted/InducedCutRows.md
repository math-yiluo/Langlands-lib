# Ordinary splitting on admitted subsystems

The double sum used in the stable splitting of Halleck-Dubé,
arXiv:2611.26750v1, Lemma 16.14 (p. 154), requires a change of
index from the Levis of each induced system to the Levis in the original
system. `InducedDatum.nodeAt` records an induced Levi as its set of roots
on the common torus. The top is the original subsystem, and `cut_liftCut`
identifies each such node with the corresponding intersection of roots.

`RootInduction.Cuts.admits_cut` proves that a present cut below an
admitting Levi is admitted at the cut Levi. Intersecting the original
coset equation proves the initial case. At a proper step, `present_child`
shows that the cut parent is present and the projected parameter is
elliptic. `cut_child` commutes projection with taking the child. If the
parameter projects to the identity, the parent already gives the desired
node. Otherwise use a proper step in the smaller Levi. In the full
invariant interval, `admits_unique` identifies the admitting Levi by its
fixed flat. `nodeAt_admits` applies these results to the induced cuts
from `InducedCutEquiv`.

`splitting_sum` reindexes each of the two sums by the order isomorphism
`cutEquiv`. A missing ambient face gives a zero term by `LeviFace.value`.
For the remaining terms, `d_liftCut` preserves the determinant and
`cut_liftCut` identifies the arguments of the two arbitrary node functions.
This equality of finite sums needs no hypothesis about integrals.
