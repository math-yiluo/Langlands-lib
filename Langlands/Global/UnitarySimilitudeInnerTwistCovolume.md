# Covolume invariance under hermitian twists

`Langlands.Global.unitarySimilitudeInnerTwistCovolume` proves
`Langlands.Global.UnitarySimilitudeInnerTwistCovolumeStatement`.
For a finite-dimensional simple rational algebra with an involution of
the second kind and any symmetric twisting unit, the two trace-compatible
slice measures give equal total masses on the rational counting quotients.

## Reduction to a pair of plane stabilizers

The proof applies `unitarySimilitudeInnerTwistCovolume_of_planeMass`.
Its single-entry reduction realizes the involution as a matrix adjoint
over a rational division algebra $D$ with second-kind involution $\theta$.
Matrix size one is covered by `AreTraceCompatible.covolume_eq_of_division`.
In larger sizes diagonalization and composition of comparisons reduce the
problem to two Gram matrices $H_x,H_y$ sharing a nonempty diagonal block
with entries $c_j$ and differing at a distinguished entry $x$ or $y$.
All these coefficients are $\theta$-fixed units. In the common matrix
chart $e$, the relative symmetric level $a$ satisfies
$$
  e(a)=H_x^{-1}H_y.
$$
The reference line has level $1$.

The reduction factors out the common multiplier quotient and expresses the
kernel masses using plane stabilizers. The two real line Haar measures have
the same small-ball normalization in a common skew basis. The two finite
line Haar measures agree on corresponding weighted levels cofinal for
divisibility by `HasFrameLineNormalization.matched`. It suffices to compare
the plane masses for these data. The original plane parameters are $x/2$
and $y/2$.

## Passing to integral dual coordinates

Use `integralOrder_isStableOrder` for $\theta$ and
`exists_integralDualScale` to find one positive integer $N$ such that
$N c_j^{-1}$, $N x^{-1}/2$ and $N y^{-1}/2$ lie in that order. The
latter two are the plane parameters for rational levels $-N x^{-1}$ and
$-N y^{-1}$. Their involution traces are $N x^{-1}$ and $N y^{-1}$.

`matrixAdjoint_divide` preserves both adjoints under simultaneous division
of the Gram matrices by $N$. With $K=H_x/N$ and $K'=H_y/N$,
`diagonalGramUnit_divide_mul` gives $K e(a)=K'$, and $K e(1)=K$.
Thus `dualGramChart_adjoint` and `isWeightedGramChart_dual` give two
weighted charts with the same reference $e,K$. Their Gram matrices are
$K^{-1}$ and $(K')^{-1}$, with common symmetric integral block
$N c_j^{-1}$.

`IsWeightedGramChart.planeMass_eq` applies to these charts with the twisted
line first, as in the finite matching hypothesis. It compares the two
positive finite weights using one common compact open plane subgroup and
the same real tube calculation. By `IsFrameAdjoint.planeMass_eq_line`,
each transported mass equals the product mass on its own rational line
domain, both for the new chart and for the original chart. Rewriting
all four masses this way and reversing the comparison proves the required
equality. No division by a quotient mass occurs.

## Shared local normalization

Composition in `TraceCovolumeComparison.of_diagonal_entries` uses
`TraceCovolumeComparison.trans_twist` to pass through intermediate
involutions. Its `AreFiniteCongruenceTraceCompatible.change_order` step
applies `similitudeCongruenceVolumeOrderIndependence` to both groups.
That theorem uses `exists_orderCongruence_relIndex_eq`, which invokes
`exists_localOrderExponentialVolume` in `SimilitudeLocalOrderVolume`.
The local exponential identifies a sufficiently deep Lie lattice with the
congruence subgroup. The common Haar factor for the two orders cancels
in the comparison of their indices. This allows intermediate stable orders
to change without changing the finite trace normalization.
