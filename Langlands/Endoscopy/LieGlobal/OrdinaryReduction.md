# Image pairs and relative factors in the ordinary comparison

`OrdinaryKernels` is the prescribed local conclusion of the ordinary
globalization argument. It uses [ordinary geometry](../LieTrace/OrdinaryGeometry.md),
including the quasi-split inner form \(S\), and the compatibility of three
kernels on \(G,S,H\) for a common character. The conclusion is
[`OrdinaryComparison`](../LieKernel/Comparison.md) over every
characteristic-zero nonarchimedean local field. This includes the existence
of the required finite orbit presentations. There is no condition of good
reduction or large residue characteristic at this place.

The notation follows J.-L. Waldspurger, *Le lemme fondamental implique le
transfert* (1997), §1.1, pp. 154–155 and Conjecture 1.2, p. 155.
The factor omits \(\Delta_{IV}\) and vanishes precisely off image pairs.
For a row \(y\) and a regular \(z\), the first sum runs over rational
orbits in the fibre above \(y\). The second runs over rational orbits in
the stable class of \(y\) and rational orbits in the reverse fibre of
\(z\). Each reverse term retains the reciprocal of the number of rational
orbits in the stable class of its representative.

`OrdinaryReductionStatement` isolates a finite-sum step. It assumes
`OrdinaryFinite`, which supplies separate transversals for these sets.
Its first clause is the no-image case of the argument of §1.4(i), p. 156,
expressed as emptiness of the entire relation `D.image`. Its second clause
expresses the general comparison using only relative factors. Given any
image pair \((y_0,x_0)\), `OrdinaryRatioAt` divides each transfer factor
in both sums by the same nonzero \(\Delta(y_0,x_0)\). This is the
normalization by a reference diagram in §2.3, pp. 160–162. The equivalence
quantifies over every such reference and all choices of the transversals.
It also applies to individual empty fibres.

This reduction uses only support and finiteness. Establishing those
transversals for the geometric data, and proving the relative identities
in the consistent case, are separate from the reduction.
