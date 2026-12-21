# Continuation of a smooth Weyl product

`SmoothModel.Product.join` multiplies two intertwiners \(A,B\) along
\(P\xrightarrow{a} Q\xrightarrow{b} S\) in the target specified by a
third lift \(w\). The input `p : Product a b w` records
\(\dot w=\dot b\dot a z\) and a chart on radical quotients. The map is
\[
   F\longmapsto \big[g\longmapsto
        \sigma(z^{-1})\, (B(A F))(g)\big].
\]
This is the composite with `Product.align` from `ArchimedeanAlignment`.
The construction and the results below are derived from that module,
`ArchimedeanTests` and the restriction of flat sections to the maximal
compact subgroup.

## Dependence on the exponent

`inPicture_align` shows that in the fixed fibers at \(b(a(x))\) and
\(w(x)\), the correction equals the correction at \(x\). Here the action
on exponents denotes `WeylLift.parameter`. Both sides have the same
restriction to the maximal compact subgroup because flat transport
preserves this restriction and the correction acts pointwise.
`inPicture_join` then computes the product with an arbitrary intermediate
base exponent \(y\).

Assume admissibility of the inducing representations \(a\sigma\) and
\(b(a\sigma)\) for their zero-Levi compact subgroups. The fixed correction
has constant scalar tests. Applying the finite-dimensional composition
lemmas twice proves `join_limit`, `join_analyticAt` and `join_meromorphic`
for the tests of `ArchimedeanTests`. The product has the intersection of
the given holomorphy domains as a domain for the meromorphic tests.

## From integrals to smooth operators

Let \(U,V,D\) be the open dense holomorphy domains for the tests of
\(A,B,J\) respectively in a complex normed parameter space.
`eq_join_of_integrals` uses a measure-preserving multiplication chart
and simultaneous integral realizations on the intersection of a nonempty
open set with \(D\cap U\cap V\). Fubini gives the product there.
`eq_join_of_open` applies the scalar meromorphic identity theorem and
separation by the Hilbert dual to extend equality on compact-finite inputs
to \(D\cap U\cap V\). `eq_join_of_scaled_integrals` permits the operators
on the initial region to be scalar multiples of these integrals by
\(c,d,cd\) respectively. The scalars and the integral operators can be
chosen separately at each point of that region.

`eq_join_at` takes limits through this dense intersection if the three
families have continuous tests at the point in question. `eq_join_smooth`
then yields equality of intertwiners on the full smooth source under
density of compact-finite vectors and continuity of both maps into the
target Hilbert induction. This argument does not construct a convergence
region, a normalized measure or an analytic family. It applies to a
length-additive step once those data and the required chart are supplied.
