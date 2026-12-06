# The root weight of a Harris middle-degree cochain vector

The tangent quotient of the Harris unitary pair at the distinguished place
\(d_0\) has the off-block basis indexed by the entries \((j,n)\) and \((n,j)\)
for \(j < n\). The entry \((a,b)\) is the noncompact root \(e_a - e_b\). For
integer exponents \(c\) at \(d_0\) its circle weight is \(c_a - c_b\).

`harrisUnitaryPositiveNoncompactRootSum` is the sum, in standard weight
coordinates, of the noncompact roots \(e_a - e_b\) whose circle weight
\(c_a - c_b\) is strictly positive. These are the positive noncompact roots
for the chamber containing \(c\) when the exponents are pairwise distinct.
For singular \(c\) the set can be smaller; for constant \(c\) it is empty and
the sum is zero. Evaluating this sum on any other exponents \(c'\) gives the sum of the circle
weights for \(c'\) over the same set of positive entries.

Let \(W\) be finite-dimensional over \(L\); the coefficient need not be
irreducible. Fix integer exponents \(c\) at every real place whose entries at
\(d_0\) are pairwise distinct, and a vector \(v\) of the dual coefficient
\(\xi^\vee\) satisfying the highest weight conditions for \(c\) under the
restricted contragredient Lie action: \(v \neq 0\); every Lie algebra element
supported on the entries \((a,b)\) of a factor with \(c_a > c_b\) kills \(v\);
and every diagonal element \(X\) acts on \(v\) by the scalar
\(\sum_i\sum_j \mathrm{wt}_{ij} X_{i,jj}\). Since \(c\) is injective at \(d_0\),
exactly \(n-1\) off-block basis entries have positive weight. Their wedge
\(x\) lies in degree \(n-1\), and \(x \otimes v\) is a nonzero vector of the
middle-degree cochain source \(\bigwedge^{n-1}(\mathfrak g/\mathfrak k)\otimes\xi^\vee\).

For every integral diagonal circle \(c'\) at all real places, this vector is
a circle weight vector. Its weight is the integer
\[
  \sum_i \sum_j \bigl(\mathrm{wt}_{ij} + \delta_{i d_0}\,
    R_j\bigr) c'_{ij},
\]
where \(R\) is the positive noncompact root sum for \(c\) at \(d_0\). The
wedge \(x\) contributes the root sum, since each basis vector of the exterior
power is a weight vector with the sum of its factors' weights. The
highest-weight condition makes \(v\) an eigenvector of the grading operator
of \(c'\) with eigenvalue \(\sum_i\sum_j \mathrm{wt}_{ij} c'_{ij}\). The
differential comparison for the dual coefficient circle shows that this
eigenvalue is an integer and that \(v\) is a circle weight vector of that
weight.

Thus the tensor of the positive tangent wedge with the chosen dual
coefficient vector is a simultaneous weight vector, of weight the chosen
diagonal weight plus the sum of the positive noncompact roots. The theorem
asserts nothing about other weights of the cochain source. For a reducible
coefficient the chosen vector may come from a summand of lower weight, and
the same exterior degree can then contain larger weights. Extremality and
multiplicity one hold under further hypotheses: for an irreducible
coefficient and exponents injective at every place,
`finrank_harrisPacketSummandCochainSourceCircle_topWeight` in
`Langlands.Shimura.PEL.HarrisPacketSummandCochainWeights` shows that the top
circle weight has a one-dimensional weight space in degree \(n-1\), no weight
space in other degrees, and that larger weights do not occur.

This is a coordinate version of the construction in the proof of Borel and
Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
Reductive Groups*, 2nd ed., II.5.3(b), item (i), printed p. 41. There the
finite-dimensional module \(F\) is irreducible with highest weight
\(\Lambda - \rho\), and the weight \(2\rho_n + \Lambda - \rho\) has
multiplicity one in \(\bigwedge^q\mathfrak p_{\mathbb C}\otimes F\) for the
middle degree \(q\). Here \(F\) is the dual coefficient and \(2\rho_n\) is the
sum of the positive noncompact roots. The module above exhibits a vector of
this weight and tests its weight along every integral diagonal circle.
