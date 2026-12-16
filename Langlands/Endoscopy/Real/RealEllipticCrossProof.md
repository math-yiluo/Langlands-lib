# Factoring the elliptic denominator by the signs of the planes

`Langlands.Endoscopy.Real.realEllipticCross` proves the finite product identity
in [RealEllipticCrossStatement](RealEllipticCrossStatement.md). Write \(a_i\)
for the multiplier on ordinary plane \(i\), \(r_i\) for its sign and
\(x_i=a_i+a_i^{-1}\) for its trace. Set
\[
 P=\{(i,j)\mid i<j,\ r_i\ne r_j\},\qquad
 B_{ij}=(1-a_j/a_i)(1-(a_i a_j)^{-1}).
\]
The proof expresses three products using the same increasing pairs.

* `split_denominator` rewrites `product a` using `denominator_orbitValue`
  and partitions the orbits by equality of the two signs. The equal-sign
  part is exactly `denominator (values r a)`, say \(D_H\), and includes every
  diagonal orbit. On the complement, `prod_orbit_pairs` combines the two
  root families for each increasing pair. Thus `product a` is
  \(D_H\prod_{(i,j)\in P} B_{ij}\).
* `monomial_pairs` removes the distinguished plane, whose shift is zero.
  For each ordinary \(i\), the shift counts the \(j\) with \((i,j)\in P\), so
  its power of \(a_i\) expands into one copy per such \(j\). The resulting
  product is \(\prod_{(i,j)\in P} a_i\).
* `cross_pairs` multiplies `orderSign` into the trace product entry by
  entry. As in `monomial_pairs`, `prod_square_pairs` uses
  `EllipticConnected.square` to group \((i,j)\) and \((j,i)\) for \(i<j\).
  Equal signs contribute one. With \(r_i=1\) and \(r_j=-1\) the contribution
  is \(x_i-x_j\). With \(r_i=-1\) and \(r_j=1\) it is \(-(x_j-x_i)\), the same
  difference. These exhaust the cases since the signs are integer units.

Finally `pair_identity` gives \(B_{ij}a_i=x_i-x_j\) on each pair in \(P\).
Multiplying these equalities and retaining the common factor \(D_H\) proves
\[
  \operatorname{product}(a)\,\operatorname{monomial}(r,a)
    = D_H\,\operatorname{crossProduct}(r,a)
\]
in \(\mathbb C\). No chamber factor or trace difference is cancelled, so the
proof includes singular tuples. The empty products also cover rank zero.
