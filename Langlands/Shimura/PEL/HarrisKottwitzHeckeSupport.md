# Finite Hecke support and convolution at a split level

Kottwitz writes the finite Hecke function in (5.1) as an away-from-\(p\)
function times the unit at \(p\), after excluding a finite set of primes.
The source is Robert E. Kottwitz, *On the \(\lambda\)-adic representations
associated to some simple Shimura varieties*, Invent. Math. 108 (1992),
printed pp. 661–662. The module gives the support and convolution calculation
for the finite adelic group of an algebra with involution.

`exists_finiteLocalSupport` applies the cofinite local image property for
an open adelic level to each representative in the supplied finite set.
It takes the intersection of those cofinite sets of places and sends the
finite complement to rational primes via `Rat.HeightOneSpectrum.primesEquiv`.
The exceptional set depends on the level and the representatives.

`awayHeckeTest` restricts a finite adelic Hecke function to the slice
\(x^p \mapsto (1,x^p)\) of `localSplit`. Suppose the level splits as
\(L_p \times K^p\). In `levelHeckeCombination_mem_localLevel`, every
nonzero term of the finite sum belongs to a double coset of a representative.
The two level factors and the representative all have local component in
\(L_p\), so the entire double coset has local component in \(L_p\).

For `heckeConvolution_splitLocalTest`, the sum defining convolution with
\(f \otimes 1_{K^p}\) can contribute only from a coset whose local component
belongs to \(L_p\) and whose away component lies in \(x^p K^p\).
The split level gives exactly one such coset, represented by \((1,x^p)\).
Left \(L_p\)-invariance of \(f\) makes the local factor of its summand
\(f(x_p)\). The result is the product of the image of `awayHeckeTest` under
the given coefficient map to \(\mathbb C\) and the image of \(f(x_p)\).
