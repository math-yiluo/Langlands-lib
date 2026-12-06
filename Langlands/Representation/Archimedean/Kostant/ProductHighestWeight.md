# Highest weights for products of complex matrix Lie algebras

`IsProductHighestWeightVector` expresses the upper triangular highest-weight
condition for a finite product of complex general linear Lie algebras.
Strictly upper triangular matrices kill the vector. A product of diagonal
matrices acts on it by the sum of the pairings of their diagonal entries
with the weight coordinates.

`exists_productHighestWeight` proves that every nonzero finite-dimensional
representation has such a vector, with
\(\lambda_{i,p}-\lambda_{i,q}\in\mathbf Z_{\ge 0}\) whenever \(p<q\) in
factor \(i\). Take the diagonal matrix with entries \(-p\), using
zero-based indices in every factor. The bracket with \(E_{pq}\) gives
\((q-p)E_{pq}\) by `Kostant.lie_unit`. An eigenspace with maximal
real part of its eigenvalue is therefore killed by the raising operators.
The commuting diagonal units preserve this eigenspace and have a common
eigenvector there by `SpecialLinearWeights.exists_common_eigenvector`.
For each pair \(p<q\), apply `GLReynolds.sl2_nat` to the operators from
\(E_{pq}\), \(E_{qp}\), and \(E_{pp}-E_{qq}\). Expanding an arbitrary
matrix in `Kostant.glBasis` gives the asserted action of all strictly
upper triangular and diagonal matrices.

`productHighestWeight_shift_strictAnti` shows that the real parts of the
coordinates after adding \(\rho_{i,p}=(n_i-1)/2-p\), the half-sum of the
positive roots in factor \(i\), strictly decrease. Thus the shifted
coordinates are pairwise distinct within each factor.
