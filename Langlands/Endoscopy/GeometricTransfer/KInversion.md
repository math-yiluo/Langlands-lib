# Infinitesimal inversion for a real K-space

This module combines the local argument of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.5.9, pp. 138–140, with the geometric transfers of I.5.7, pp. 134–135. It works over a prescribed set $O$ on the source and prescribed sets on the target groups. The source directions in `Z.Fibers s O` are taken over `KOrbital.locus O`. This permits both the default geometric semisimple class and a specified (st1) class under the corresponding hypotheses. The auxiliary supports upstairs are the inverse images of the semisimple loci downstairs.

## Local tests

Fix `KDiagram.Fibers` with closed coefficient models and component orbit representatives, and a family of continuous maps with the matching and support data of `Fibers.Matching`. `Fibers.Directions` requires separating regular directions with bounded inversion in terms of stable orbital values along rays over the target supports. Applying `Ray.Directions.injective` to the local maps gives `localTests_injective`. The dual splitting argument of `JetSplitting` makes this a closed embedding. In particular the subspace topology on its image agrees with the local source topology.

Under `Compatible` the restrictions and automorphisms descend to the local spaces. `solutions` is the simultaneous kernel of the maps for irrelevant restriction, noninvariance at an occurrence and disagreement of the averages at two occurrences. Assuming coverage, the projected global image and the graded hypotheses `JetFiltration`, the lifting argument of `JetFiltration.local_image` proves `localTests_range`. `localEquiv` then identifies the source with `solutions` by a continuous linear equivalence.

## Distributions

For finite elliptic index set, `exists_sum` already follows from local injectivity, the continuous dual surjectivity of `KLocal` and the identity of `KLocalSum`. It gives a finite sum representation for every measured geometric distribution over the source support $O$. Each term uses the stable space over the specified set, which can be empty.

With the hypotheses for `localTests_range`, `relations` is the sum of the ranges of the measured transposes of the three families of local equations. By `KLocal` it equals the kernel. The first isomorphism theorem gives `quotientEquiv` from the quotient of the stable distribution tuple space by `relations` to the measured geometric space on the K-space. By `quotientEquiv_apply` the class of a tuple maps to the sum of its individual transfers. These results remain conditional on the indicated geometric inputs, including identification of the support sets, regular inversion and the closed coefficient and filtration descriptions.
