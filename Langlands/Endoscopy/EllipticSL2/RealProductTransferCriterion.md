# Testing singular matching on a fixed transfer

Let \(E\) give regular rows and \(D\) a singular value on pairs of an
archimedean test and a finite test. The archimedean test belongs either
to a source type \(F\) or to a target type \(G\).
`MatchesSingular E D` means that for any source and target tests, equality
of all regular rows implies equality of the singular values. The finite
tests on the two sides can be different.

Suppose a fixed map \(T:F\to G\) preserves every regular row with the
finite test unchanged. Assume also that on target tests alone, any finite
list of singular values is given by a common finite linear combination
of regular rows. Then the following conditions are equivalent.

* The same interpolation holds on the union of source and target tests.
* For every \(f\) and every finite test \(y\), the singular values on
  \((f,y)\) and \((Tf,y)\) coincide.
* `MatchesSingular E D` holds.

In `interpolation_iff_graph`, precomposition with the map sending source
tests to their transfers and fixing target tests extends target interpolation
to all tests. In the other direction, `Interpolates.eq` compares any two
tests with equal rows. `interpolation_iff_matchesSingular` uses this and
the regular matching of \(T\). These arguments require no linear structure
on the test types.

## Interpolation on the target

`interpolate_read` verifies the target hypothesis for products of real
elliptic torus presentations. Take a nonsquare \(d\) in a number field,
a nonempty finite selection of real places with nonsquare images of \(d\),
and an open set \(W\) of coordinates at finitely many finite places.
For each real sample choose a lift \(\sigma\) projecting to that sample.
With \(v\) a globally sampled regular point, the row is
\[
 E_y(v) Q(v)\,
 \operatorname{read}_D(g,\sigma(\operatorname{index}(v))).
\]
The finite factor \(E\) satisfies `FiniteContinuous`, and \(Q\) is any
nonvanishing complex function on the rows. The singular value is
\(\sum_k c_k(y)\operatorname{read}_D(g,b_k)\) for a finite family of
lifts \(b_k\) and coefficients \(c_k\) each interpolable from \(E\).
The lifts need not be distinct or central.

The proof changes variables by `transport` and uses `read_transport`.
The sample weights combine with \(Q\) and drop out by
`interpolates_mul_units_iff`. Each target weight goes into its coefficient
by `factor_unit_iff`. The weak approximation result `interpolate_factor`
interpolates each resulting product, and `Interpolates.sum` combines them.
`interpolate_read_finite` specializes to Schwartz–Bruhat tests on the
coordinate space and finite sums of point masses in `LocalRow d W`,
using `interpolate_finiteDistribution`.
