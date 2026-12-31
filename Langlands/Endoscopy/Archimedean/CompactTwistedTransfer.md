# Simultaneous compact type control from imaginary transfer identities

`CompactTransfer.CompactTwistedTransferStatement` combines the spectral reductions of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.3–5, pp. 460–464. It gives a conditional form of the compact type corollaries and strengthens the choice of common representatives by linear algebra.

## Hypotheses

The tests form a product over finitely many components. For each of finitely many data $z$, a complex linear map $T_z$ takes tests to a stable quotient. A single component and datum are allowed. The quotient kernels and transfer maps are supplied as data.

* The source transform $\Phi$ has image the fixed subspace of a group action by continuous linear equivalences of Paley–Wiener families. The action preserves spectral types. The infinitesimal character blocks $B$ and labels $j_0$ satisfy `Labels` for the shift $\delta$, identifying each character orbit on the shifted fixed space with its prescribed type. The fixed Weyl group is finite.
* Each stable transform $\Psi_z$ is injective. Its labels are auxiliary orbits. An equivariant bijection on parameters for a group inclusion induces the map $q_z$ from these orbits to source spectral types.
* On both sides `TypeComparison` gives finite spectral support bounds from finite compact type bounds, and compactly bounded representatives for transforms with fixed finite spectral support. On the stable side the compact bound refers to the image of a bounded test space in the quotient.
* `ImaginaryRows` expresses each coordinate of $\Psi_z T_z$ on imaginary twists as a finite linear combination of source traces of transferred elliptic vectors of the mapped type. Within a term the vector is fixed and the twist varies by an entire map. The zero combination is allowed. The transfer data in these expressions include the central intertwining and parameter comparison in `EllipticCenterTransfer`.

The statement does not construct the geometric transforms or establish these hypotheses for real groups.

## Conclusions

`Control` gives compact-finite representatives for the transfers of every compact-finite test, uniformly bounded in each datum for a fixed source bound. Conversely, given compact type bounds in all targets, every tuple **in the joint image** satisfying these bounds admits one source representative with a uniform finite compact type bound.

More precisely, there are commuting linear projectors $\pi_s$ on tests indexed by finite sets of source types. They realize the cut to $s$ on $\Phi$ and the cut to $q_z^{-1}(s)$ on each $\Psi_z T_z$. Composition corresponds to intersection. Each projector depends only on the retained coordinates and is the sum of the singleton projectors. Its compact bound is the union of the assigned singleton bounds.

There is a linear section $\sigma$ of the tuple map on its range. For any family of target compact bounds, a single finite $s$ works for every such tuple $y$ in the range. The test $\pi_s(\sigma y)$ has the indicated compact bound and transfers to $y$. The linear choices are algebraic. The statement makes no continuity assertion for them and imposes no surjectivity onto the full product of stable quotients.
