# Weil measures for a counting covolume over an open image

`compatibleMeasureExists_counting` applies compatible quotient-measure
existence to counting measure on a discrete subgroup of a second-countable
locally compact Hausdorff group with two-sided Haar measure.

For a continuous homomorphism \(q:G\to J\) and a discrete subgroup
\(\Delta_J\le J\), `preimageHaarMeasure` uses
`haarRescaleAtOpenEmbedding` along the open inclusion
\(\ker q\hookrightarrow q^{-1}(\Delta_J)\). With the given locally compact
second-countable topologies and Borel structures, this rescales a choice of
Haar measure on \(q^{-1}(\Delta_J)\) to restrict to the prescribed kernel Haar
measure.

`IsCompatible.measure_univ_count_openImage_of_kernel` starts with a
continuous open homomorphism \(f:G\to D\) of second-countable locally compact
Hausdorff groups, with \(D\) abelian. Write \(J=f(G)\), \(q:G\to J\) for the
restriction, \(K=\ker q\), and \(\Delta_J=\Delta\cap J\) for the intersection
viewed as a subgroup of \(J\). Assume \(f(\Gamma)=\Delta\cap J\) for discrete
subgroups \(\Gamma\le G\) and \(\Delta\le D\), and assume \(J\) meets every
coset \(\Delta y\). Supply Haar measures with right invariance on \(G\) and
\(K\), Haar measure on \(D\), and compatible measures on the three counting
quotients \(\Gamma\backslash G\), \((\Gamma\cap K)\backslash K\), and
\(\Delta\backslash D\). A compatible measure on \(K\backslash G\) must push
forward to the restriction of the given Haar measure on \(D\) to \(J\).
Then the first counting quotient mass is the product of the other two.

The proof constructs the other measures required by
`IsCompatible.measure_univ_count_openImage`. Restriction gives Haar measure
on \(J\). Since \(D\) is abelian, \(H=q^{-1}(\Delta_J)\) is a closed normal
subgroup of \(G\), so its Haar measure is two-sided. `preimageHaarMeasure`
normalizes it using the prescribed kernel measure. The canonical isomorphism
from the copy of \(K\) inside \(H\) to \(K\) transports that kernel measure.
Compatible quotient-measure existence supplies the measures for the
intermediate quotients.
