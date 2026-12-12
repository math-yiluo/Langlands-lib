# Convergence of special unitary volume factors

`specialUnitaryEulerVolume` is the expression
\(\prod_{j=2}^{n}(1-\epsilon^j q^{-j})\). With the split sign
\(\epsilon=1\) or the nonsplit sign \(\epsilon=-1\), this is the usual
finite-field order divided by \(q^{n^2-1}\) for the corresponding
special linear or special unitary group of degree \(n\ge 1\). In the
split case, counting ordered bases gives the general linear order, and
the determinant has image of order \(q-1\). In the nonsplit case, a
diagonal isometry realizes every determinant in the norm-one group of
order \(q+1\). Dividing by the determinant image and normalizing by
\(q^{n^2-1}\) leaves the factors with \(j\ge 2\) in each case.
[Wall, equation (2.6.1)](https://doi.org/10.1017/S1446788700027622).

The Lean definition uses `Real.toNNReal` on each factor. When \(q>1\)
and \(|\epsilon|\le 1\), each factor is positive, so this coercion
preserves its real value.

For each fixed \(j\ge 2\), the absolute corrections at the finite places
are bounded by \(q_v^{-j}\) when the local signs have absolute value at
most one. `HeckeEulerProduct.summable_absNorm_rpow` gives summability of
this bound, and Mathlib's logarithm and exponential lemmas give a positive
product limit. `hasProd_pos_specialUnitaryEulerVolume` combines the
finitely many degrees. `hasProd_pos_specialUnitaryEulerVolume_above`
reindexes the places over a set of base places as the disjoint union of
the finite sets above them and groups the convergent product by base
place.
