# Centrality under a torus map

`rootCentre` proves `RootCentreStatement`, the root lattice form of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.6–7, p. 10, especially I.1.7 (1).

For a test scheme $U$, `RootCentre.map_center` uses `splitRootKernelCenter`
to write a central image of $t$ as the image of a torus point killing
all roots. The torus inclusion is a monomorphism, so this point equals
$t$. Evaluation at $t$ becomes a $\mathbb Z$-linear map by writing the
units additively. Its kernel contains the span of the roots, hence every
pulled-back root. Compatibility of evaluation with composition and a
second application of `splitRootKernelCenter` give centrality in the target.

For a central geometric point, `mem_center_of_commute_rationalPoints`
applies by smoothness and separatedness. This density result gives
centrality on all test schemes. `RootCentre.lift_unique` now uses the
same root kernel theorem and monomorphism to obtain the unique torus
lift. In `RootCentre.restriction_unique` the lifts preserve one and
multiplication by uniqueness. Compose with the torus map and the target
torus inclusion. The test scheme result places the image in the centre
of the point group. The prescribed value on each lift gives uniqueness
of the homomorphism.
