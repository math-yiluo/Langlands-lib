# Uniform estimates for pairs in a lattice

`HasReciprocalLatticePairs L` requires a single $C\ge1$ for every real
linear automorphism $g$ of absolute determinant one and every assignment
of a half-dimensional subspace $K(x)$ to each nonzero lattice vector $x$.
For each such choice there must be $s\ge1$ and lattice vectors $x,y$ with
$$
  x\ne0,\qquad y\notin K(x),\qquad s\|gx\|\le C,\qquad \|gy\|\le sC.
$$

`hasReciprocalLatticePairs_span` proves this for the integer span of a real
basis of a nontrivial finite-dimensional normed space. The result transfers
`exists_lattice_reciprocal_pair` to a norm that need not come from an inner
product. This allows its use with maximum norms on pairs of algebra elements.

Transport the basis to Euclidean space by a fixed linear equivalence $e$.
The fundamental domain of its integer span is bounded, so has finite Haar
measure. Balls exhaust the space of infinite Haar measure, giving a fixed
radius $R$ large enough for the Minkowski estimate. Apply the Euclidean
result to $ege^{-1}$ and the images $egK(x)$, which ensures that the second
vector pulled back by $e^{-1}$ avoids $K(x)$. The operator norm of $e^{-1}$
converts the Euclidean bounds to the stated ones with
$C=\max(1,\|e^{-1}\|R)$.
