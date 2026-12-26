# Proof of the rational maximal torus lift

`rationalLift` combines the constructions of §§2.2–2.3 and 2.7 of Kaletha, arXiv:2209.14357v2.

Apply `LocalDuality.torusFundamental` to the identity of the maximal torus followed by its inclusion. The resulting equality on cocharacters identifies the composite with the lattice projection. Evaluate a two-cocycle at a Galois pair and a cocharacter, then dualize to get the claimed identity of kernel homomorphisms.

`quasiSplit` supplies the splitting of the full family and both group extensions. The topologies on the three groups of torus points $T(F),R(F),S(F)$ are locally compact Hausdorff group topologies by the affine points theorems. Apply `maximalTorus` to the ordinary preimage diagram and the splitting with its cochain evaluation formula. This supplies the required lift on the same presentation.

For `directPushouts`, compose the map from the original torus cover to its pushout by $p$, the given lift and the map to the group pushout by $x$. This induces $x p$ on the kernels by `compactPushoutAt`. `coverSquare` now gives existence, uniqueness and the topological pullback property for the pushout of the torus cover directly by $x p$. Exactness for its application follows from `dualPullbackExact` for the torus and the splitting result for the group.
