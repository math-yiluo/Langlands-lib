# Finite spectral expansions for Rayleigh estimates

For fixed symmetric operators \(D_i\) on a common real domain, write
\(\Delta=\sum_i D_i^2\) and measure the domain norm by a map \(j\)
into an inner product space. `HasEigenExpansion` asks for a decomposition
of each domain vector into finitely many eigenvectors of \(\Delta\),
indexed by their distinct real eigenvalues. `LaplaceSymmetric` for a test
\(J\) means symmetry of \(\Delta\) in the pairing induced by \(J\).
It holds for \(j\) by symmetry of each \(D_i\).

The two transfer lemmas are direct consequences of orthogonality.
Symmetry in each pairing forces the cross terms between components of
distinct eigenvalues to vanish. Also,
\(\langle ju,j\Delta u\rangle=\sum_i\|jD_i u\|^2\), so unit eigenvectors
have nonnegative eigenvalue. Assume both the expansion and symmetry in the
test pairing. Normalize each component with nonzero image under \(j\).

* `HasEigenExpansion.weighted` assumes injectivity of \(j\). A bound
  \(1\le e+a(1+r)+t\|Ju\|^2\) on unit eigenvectors of eigenvalue \(r\)
  then gives
  \(\|ju\|^2\le(e+a)\|ju\|^2+a\sum_i\|jD_i u\|^2+t\|Ju\|^2\)
  on every vector, by summing the bounds multiplied by the squared
  component norms.
* `HasEigenExpansion.power` takes a bound \(b\le(1+r)^m\|Ju\|^2\)
  on unit eigenvectors. On each component \((1+\Delta)^m\) acts by
  \((1+r)^m\). Its squared factor dominates \((1+r)^m\) on components
  with nonzero image under \(j\), and the other components make a
  nonnegative contribution to the right side. Hence
  \(b\|ju\|^2\le\|J(1+\Delta)^m u\|^2\) for every vector.
