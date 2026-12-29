# From spectral counting to multiplicities

`MultiplicityCounting.Statement` addresses the counting step of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.3 (2)–(3), pp. 1231–1232. Its input is
`CountedDiscreteSpectrum` for a unitary adelic action. Fix a compact
open finite level \(U\), and write \(B\) for the corresponding spectral
resolution, with polynomial count \(C R^b\) for the dimensions of blocks
of size \(1+|s|\le R\).

Every irreducible subrepresentation containing a nonzero level-fixed
vector contains a unit vector in a block of nonzero eigenvalue. Take any
family of irreducibles with distinct isotypic parts and choose one such
unit eigenvector in each, with eigenvalue \(s_i\). Then the multiplicity
spaces are finite dimensional. Their dimensions \(m_i\) satisfy
\[
   \sum_{i\in t} m_i \le C R^b
   \qquad(1+|s_i|\le R \text{ on the finite set }t,\ R\ge1).
\]
In particular, \(\sum_i m_i/(1+|s_i|)^k\) converges for \(k>b\).

The last assertion allows a further family of terms \(j\) with sources
\(\sigma(j)=i\), complex coefficients \(z_j\) and nonnegative sizes \(r_j\).
Suppose each finite subsum of \(|z_j|\) over a fibre is bounded by
\(M m_i\), and
\[
    1+|s_{\sigma(j)}|\le D(1+r_j)^a,\qquad D\ge1.
\]
Then the weighted count for \(1+r_j\le R\) is at most
\(M C D^b R^{ab}\). Hence the series of \(|z_j|/(1+r_j)^k\) converges
for \(k>ab\). The fibre estimate and the comparison with the chosen
infinitesimal character size are hypotheses for applying this last step
to the proper Levi contributions.
