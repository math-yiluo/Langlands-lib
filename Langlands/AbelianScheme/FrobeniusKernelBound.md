# Kernels annihilated by Frobenius

Let $G$ be a finite group scheme over a finite field $k$ of cardinality $q$, with coordinate ring $B$ and augmentation ideal $I$. If its $q^n$-power Frobenius factors through the identity section as the constant map, then `group_bound` proves
$$\operatorname{rank}G\le (q^n)^{\dim I/I^2}.$$

We use the global functions on the base as scalars. The affine presentations by spectra of global functions give a pullback square with horizontal isomorphisms. Base change for finite flat rank and the rank of the free module over the base field identify the rank with the dimension of $B$. Applying the Frobenius equality on global sections sends $b\in I$ both to $b^{q^n}$ and to the image of its zero augmentation. Now `augmentation_bound` applies.

For an abelian scheme $A$ over $k$, suppose the $n$-th power of field Frobenius equals $z f$ in the endomorphism ring. The kernel inclusion followed by $f$ is the trivial homomorphism by the kernel square, and remains trivial after composition with $z$ (`kernel_mul`). Naturality of absolute Frobenius along the kernel inclusion and cancellation of this closed immersion give the asserted constant map on $\ker f$ (`kernel_frobenius`).
