# The Weyl filtration of Borel coinvariants of genuine principal series

`KPPrincipalBorelJacquetStatement` gives Kazhdan–Patterson Proposition
I.2.1 in the normalized Jacquet convention. Over a nonarchimedean local
field \(F\), take a normalized central cocycle for \(\mathrm{GL}_r(F)\) with
coefficients in \(\mu_n(F)\) and \(n\) nonzero in \(F\). The supplied local
splitting determines the cover topology. The genuine inducing datum
\(P\) specifies a maximal commutative subgroup of the covered torus and
a continuous character restricting to the prescribed faithful
coefficient character. In the Kazhdan–Patterson specialization, \(F\)
contains a primitive \(n\)-th root of unity and the cocycle comes from the
type A Steinberg kernel with inverse Hilbert-symbol defects and the
specified parameter-\(c\) determinant twist.

Let \(J\) be the actual normalized Borel Jacquet module of the genuine
principal series of \(P\). Choose a lift \(g_w\) of each permutation
matrix \(w\). Put \(\tau_w\) equal to the genuine torus induction of the
Weyl pullback of \(P\) along conjugation by \(g_w^{-1}\). The module \(J\)
has a finite composition series with indices in bijection with the
Weyl group, with graded representation \(\tau_w\) at the corresponding
index. When the central character is regular, \(J\) is isomorphic in the
smooth category to the direct sum of these torus representations.

The source uses unnormalized Borel coinvariants, so its factors are
\(\tau_w\) twisted by \(\delta_B^{1/2}\). The normalized Jacquet functor in
the statement removes that factor. The construction of the actual
Bruhat filtration and its Weyl pullbacks is in `CoverBorelOrbit`. The
statement retains the generic locally split cocycle scope of that
geometry and of `KPPrincipalSeriesHomStatement`.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984). See §I.1, pp. 57–58 (PDF pp. 24–25), and Proposition I.2.1,
p. 61 (PDF p. 28). [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
