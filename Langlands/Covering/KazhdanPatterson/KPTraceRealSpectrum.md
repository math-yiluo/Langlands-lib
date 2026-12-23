# Ordered complex spectra for the spin comparison

`RealSpinSpectrum` records a real invertible matrix $x$ and an ordered list
$z$ of nonzero complex numbers such that the characteristic polynomial over
$\mathbb C$ is $\prod_i(X-z_i)$ and the $z_i^2$ are pairwise distinct.
This formulation of the spectral hypotheses in `RealSpinOrbitalIdentity`
allows changing a pair of roots at fixed indices.

* `of_diagonal` obtains the factorization by conjugacy invariance of the
  characteristic polynomial. The roots themselves are distinct. Separability
  descends to $\mathbb R$, so $x$ is regular semisimple. Over $\mathbb C$ the
  polynomial determines the conjugacy class by separability, giving the
  diagonalization needed to show that $x^2$ is regular semisimple too.
* Complex conjugation fixes the polynomial, so each conjugate occurs among
  the roots. If some root is nonreal, `exists_pair` gives indices $i<j$ with
  $z_j=\overline{z_i}$ and both real and imaginary parts of $z_i$ nonzero.
  A purely imaginary root would have the same square as its conjugate.
* If all roots are real and the dimension is positive, `match_of_real`
  proves `RealSpinMatchAt` for any Abel pair with sign `kpTraceRealRootSign`
  of this list. The real diagonal with entries $\Re z_i$ has the same
  characteristic polynomial, as seen after extension to $\mathbb C$.
  Separability now gives a conjugating matrix over $\mathbb R$, so the
  diagonal matching theorem and its conjugation transport apply.
