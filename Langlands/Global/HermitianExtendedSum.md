# Real chart comparison for an extended diagonal form

Consider a finite nonempty diagonal block with symmetric coefficients over
a finite-dimensional simple rational algebra with an involution of the
second kind. Add a hyperbolic plane. For a compact open set $K$ in the
finite adelic space and measures $\nu_i$ concentrated on their respective
rational levels, define the weights
$$
  w_i=(m_i-a)\nu_i(K)
$$
using real-valued measure evaluation. The conclusion of
`mass_eq_of_planeChartSum` is $m_i=a$ at any level where $K$ has finite
measure and contains a point of the support of $\nu_i$, provided the
modulated and dilated chart integrals satisfy a uniform bound.

This is a specialization of `rationalWeight_eq_zero_of_chartLevelSum`.
The diagonal part `realPlaneBlock` is symmetric by `diagonalPair_swap`
and homogeneous of degree two by linearity of the involution and
bilinearity of multiplication over the reals. Write $d$ for the real skew
dimension and $n$ for the product of $d$ and the number of diagonal
coordinates. By `finrank_real_eq_twice_skew` and the dimension of a finite
product, the block has real dimension $2n$ and the full space has dimension
$2(n+2d)$. In particular $n>0$ and `planeChartSum` uses exponent $n+2d$.

A nonzero weight forces positive measure on $K$. Hence the corresponding
finite level lies in the compact image of $K$ by the Hermitian value map.
With this support bound, the chart theorem applies to a test whose three
coordinate integrals give one and a compactly supported level cutoff
continuous and nonzero at the origin. A bound uniform in positive dilations
and real linear modulations forces each weight to vanish. At a level meeting
the stated support and finiteness conditions, openness of $K$ gives strictly
positive real measure, so the mass difference vanishes as well.
