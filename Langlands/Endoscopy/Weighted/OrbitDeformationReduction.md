# Logarithmic products in an orbit chart and the signed Levi deformation

This module proves the two halves of
[`OrbitDeformationStatement`](OrbitDeformation.md). The first,
`orbitProducts : OrbitProductsStatement`, has no hypotheses. The second,
`orbitReduction_of`, derives `OrbitReductionStatement` from two results on
chamber weights from Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.5. They are taken as hypotheses:

- `RootHullStatement` from [RootWeight](RootWeight.md). Only its first
  assertion is used: for positive orthogonal negative heights $H$, the
  symmetric root modification `modified a H α t` is a chamber family, for
  every real parameter $t$.
- `SignedLeviStatement` from [LeviWeight](LeviWeight.md), the regrouping of
  the modified weight as the sum of the intermediate weights times their
  signed basis sums.

It also uses two proved results: `RadicalOrbit.term_integrable_eq` from
[RadicalTermsProof](RadicalTermsProof.md) and
`ChamberWeight.logExpansion : LogStatement` from
[ChamberWeightProof](ChamberWeightProof.md).

## The chart of a tuple

`LogChart.select L p` is the chart for a tuple $p\colon \mathrm{Fin}\,k\to\Omega$.
Its polynomial vectors are $P_{p(i)}$ and all of its logarithms are signed.
Every other field (compact set, measure, density, coordinates and degree
bound) is that of $L$. Its norms are thus the norms of $L$ read through $p$.
`LogChart.select_nonvanishing` shows that it inherits the nonvanishing
condition. Repeated entries of $p$ cause no trouble.

## Products of logarithms

Let $C$ be an orbit chart and $p$ a tuple. Unfolding `OrbitChart.product`
and `OrbitChart.values` shows that the weight `C.product p` at $(b,x,n)$ is
exactly the signed logarithmic weight of `C.L.select p`. It is evaluated at
the split parameters $p_b$ and at the new radical variable
$z=\theta(x,c_x(n))$, where $c_x$ is the radical change for $a(b)\xi(x)$.
The weight condition in the definition of `radicalTerms` therefore holds
everywhere, not only on $K$. All other conditions are fields of $C$. So in
`orbitProducts` the chart `C.L.select p`, together with the orbit,
measures, test, coordinates and multiplier of $C$, witnesses that
`C.orbital (C.product p)` lies in `radicalTerms` with the same degree bound.
The same data satisfy the hypotheses of `RadicalOrbit.term_integrable_eq`.
The first part of its conclusion is the successive integrability
`C.IntegrableAt (C.product p) b`, which holds for all $b$ near one in
general position.

## Successive integrals of finite sums

`Successive dy dx du f` states the three integrability conditions of
`OrbitChart.IntegrableAt` for a function $f(y,x,n)$. By
`OrbitChart.integrableAt_iff`, `IntegrableAt w b` is `Successive` for
$f=\mathrm{pull}_b\cdot w_b$. `OrbitChart.orbital_apply` writes
`C.orbital w b` as $\mathrm{factor}(b)$ times the iterated integral
$\int_Y\int_X\int_N f$. The following facts are elementary.

- `Successive.const_mul` and `triple_const_mul`: constants pass through the
  three integrals and preserve successive integrability.
- `triple_sum`: the iterated integral of a finite sum of successively
  integrable functions is the sum of the iterated integrals. Integrability
  holds for all indices at once almost everywhere, since the index type is
  finite. This allows `integral_finsetSum` at each stage.
- `triple_congr`: functions equal almost everywhere in $n$, for almost every
  $x$, for almost every $y$, have the same iterated integral. No
  integrability is needed.

## The reduction

Let $A$ be Levi data on $C$ with coordinates $Y_{P,\omega}$, and fix a
parameter $b$. `LogStatement`, applied to the root set, the Levi space, the
index set $\Omega$ of the chart and $Y$, gives coefficients
$c_j\in\mathbb C$. They are indexed by tuples
$j\colon\mathrm{Fin}\,n\to\Omega$, where $n$ is the dimension of the relative
space. These coefficients are fixed before any variable is chosen. The
candidate linear combination is
$$
g=\sum_j c_j\,\mathrm{orbital}(\mathrm{product}_j),
$$
which lies in the span of `radicalTerms` by `orbitProducts`.

Take $b$ near one in general position such that the coordinate formulas
of `HasCoordinates` hold, the intermediate weights are successively
integrable, and so are the products for every $j$. Each of these holds
eventually, and there are finitely many tuples $j$.

*Pointwise identity.* Fix $y$, then $x$, then $n$, each outside a null set.
If $\mathrm{pull}_b(y,x,n)=0$, both sides below vanish. Otherwise
`HasCoordinates` gives heights $H$ with $-H$ positive orthogonal, the
intermediate heights $G_L=A.G\,L\,b\,x\,n$ under $H$ with $-G_L$ positive
orthogonal, and a translation $z$ with
$$
\mathrm{modified}(H,\alpha,t_b)_P=z+\sum_\omega\log(\mathrm{values}_\omega)\,Y_{P,\omega},\qquad
t_b=\mathrm{parameters}(\chi,c,b),
$$
for every chamber $P$. `SignedLeviStatement` gives
$$
\sum_L \mathrm{coefficient}_L(b)\,\mathrm{twistedWeight}(L,G_L)
  =\mathrm{twistedWeight}(a,\mathrm{modified}(H,\alpha,t_b)).
$$
`RootHullStatement` shows that the modified heights form a chamber family.
`LogStatement` then rewrites the right side as
$\sum_j c_j\,\mathrm{logWeight}(\mathrm{values}\circ j)$. Multiplying by
$\mathrm{pull}_b$ gives
$$
\sum_L \mathrm{coefficient}_L(b)\,\mathrm{pull}_b\,\mathrm{weight}_L
  =\sum_j c_j\,\mathrm{pull}_b\,\mathrm{product}_j .
$$
This identity holds almost everywhere in this nested sense.

*Integration.* Each `C.orbital (A.weight L) b` is $\mathrm{factor}(b)$ times an
iterated integral, and `coefficient L` does not depend on $(y,x,n)$. Hence
`triple_const_mul` and `triple_sum`, applied with the integrability
hypothesis on the intermediate weights, turn `A.deformation b` into
$\mathrm{factor}(b)$ times the iterated integral of the left side. By
`triple_congr` this equals the iterated integral of the right side.
`triple_sum` and `triple_const_mul` again, now with the integrability from
`orbitProducts`, give $g(b)$. This proves `GenericEq S A.deformation g`.
