# Spherical bounds on coefficients

Let \(G\) be a locally compact second-countable Hausdorff topological group
and \(K\) a compact subgroup, both with their Borel σ-algebras. Let \(\mu\)
be left and right invariant, inversion invariant, σ-finite, finite on
compact sets and positive on nonempty open sets. Use a probability measure
\(\nu\) on \(K\) that is left and right invariant and invariant under
inversion. The representation \(\pi\) on a complex Hilbert space is strongly
continuous and unitary. Let \(\phi\) be positive, continuous, symmetric
under inversion and \(K\)-bi-invariant, and satisfy the spherical product
identity for \(\nu\).

For \(v,w\) in the Hilbert space suppose the diagonal coefficient of \(v\)
lies in \(L^p(\mu)\) for every \(p>2\). Write \(a(x)=\langle w,\pi(x)v\rangle\),
with the inner product linear in its second entry. The estimates for the
integrated action bound the compact double average by
\[
\int_{K\times K}|a(kxl)|\,d(\nu\otimes\nu)(k,l)
\le \phi(x)\|v\|\|w\|.
\]
For a nonnegative bi-invariant compactly supported continuous test \(H\),
apply the integrated-action estimate to \(H\overline a/(\delta+|a|)\)
with \(\delta>0\). The error in replacing \(|a|^2/(\delta+|a|)\) by
\(|a|\) is at most \(\delta\). Taking \(\delta\) to zero bounds
\(\int H|a|\) by \(\|v\|\|w\|\int H\phi\).
Take \(H\) to be the compact double average of a nonnegative compactly
supported continuous test. The pairing identity for this average passes
it to \(|a|\) and \(\phi\), and the average fixes \(\phi\). A continuous
test supported where a strict violation holds would contradict the
resulting integral inequality.

`SphericalCoefficientBoundStatement` bounds \(|a(x)|\) by \(C\phi(x)\)
for a constant \(C\ge 0\) when the \(K\)-orbits of \(v\) and \(w\) both
have finite-dimensional span. For this step, \(\nu\) is also positive
on nonempty open sets. Reproduce \(v\) and \(w\) by continuous compact
weights, expand both entries of the inner product, and use unitarity
and Fubini to obtain the weighted integral of \(a(k^{-1}xl)\).
The product of the sup norms of the weights bounds the absolute
value by a constant times the unweighted compact average. Inversion
in the first compact variable preserves its measure.

The proof uses the convolution moment method and compact reproduction
from Cowling, Haagerup and Howe, *Almost L² matrix coefficients* (1988),
Theorems 1 and 2. The pointwise estimate here uses the localized tests
and bounds the coefficient with a constant depending on the vectors.
