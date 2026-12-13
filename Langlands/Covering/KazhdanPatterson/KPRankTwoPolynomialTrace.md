# Direct trace comparison in one spherical variable

`KPRankTwoPolynomialTraceStatement` is an internal sufficient input for
[the expansion in powers](KPRankTwoTraceExpansion.md). It takes the same
number field, even degree, twist-zero data, genuine character, local models,
right-invariant nonzero finite measure and metic spherical cuspidal realization
$S$. As there, for all sufficiently large finite sets $V$ and all supplied
irreducible admissible components, splitting data and covering Haar measures,
it asks for linear Haar measures, genuine discrete subspaces of the given
quotient $L^2$ indexed by $I$, and their irreducible admissible isotypic
components at $V$. It imposes the same finite matching condition, namely
anti-genuineness and the full orbital identity on the regular power locus.

## Spherical data

`KPRankTwoPolynomialTrace` uses real coordinates $x_{iw}$ for $i\in I\sqcup J$
and $t_w$ for $S$, all in $[0,1]$, at the places $w$ outside $V$. For $i\in I$,
equality $x_{iw}=t_w$ must give `KPOutsidePrincipalPair`. This gives local
splitting data compatible with the topology at that place and an inducing
character for a full irreducible genuine principal series isotypic in the
specified subspace. Its ordinary `rankTwoTransfer`, formed with the two
central power parameters, must be irreducible and realize the component of
$S$ via the given completion equivalence. The twisted torus law is part of
the data. For $j\in J$, one needs an isobaric datum different from that of
$S$ and attached spectral systems for both. At cofinitely many places where
they and the coordinates are defined, equality of coordinates must imply
equality of their Euler polynomials.

## Estimate

Write $p_i$ and $q$ for the products of covering and ordinary traces at $V$.
There must be a distinguished outside place $w_0$, complex coefficients
$a_i$ and a single nonzero complex coefficient $b$, all independent of the
finite tests. For each matching pair $(f,\tilde f)$ choose auxiliary
coefficients $c_j$ for $j\in J$, and put $c_i=a_i p_i(\tilde f)$ on $I$.
For every finite outside set $T$ and real polynomials $R_w$ write

$$
 d_i=c_i\prod_{w\in T}R_w(x_{iw}),\qquad
 B=b q(f)\prod_{w\in T}R_w(t_w).
$$

Require `KPSphericalPolynomialBound` in the variable $w_0$. Thus $d$ is
summable and there exists a finite atomless positive measure $\mu$
concentrated on $[0,1]$ such that for every real polynomial $Q$,

$$
 \left|\sum_i Q(x_{iw_0})d_i-Q(t_{w_0})B\right|\le\int |Q|\,d\mu.
$$

The set $T$ may contain $w_0$, in which case $R_{w_0}$ and $Q$ both enter.
The measure may depend on $T,R$ and the finite tests.

## Motivation and scope

Y. Z. Flicker, *Automorphic forms on covering groups of GL(2)*, §4.0–4.2,
pp. 163–170, especially §4.1 (2) and §4.2 Lemmas 1 and 2, compares the
discrete difference to a continuous intertwining expression. In a fixed
unitary central character sector, a model for the coordinate is the sum of
the two Satake parameters divided by a square root of their product, then
rescaled by an affine map using a uniform bound at that place. On the
unitary continuous line a nonconstant cosine has null fibres, so pushing
forward the absolute density would yield the majorant. A single detecting
choice at infinity would supply $b$ and the $a_i$. Subsequent scalar
multiplication of this choice preserves homogeneous orbital vanishing.

This formulation does not assert an identification of the numerical
coordinates with Satake transforms. To establish it by that route requires
the global trace formulas including residual terms, the comparison of the
centre, star maps and measure conventions, matching at the infinite places
with the singular orbit condition of pp. 163 and 165 even for nonsplit real
covers, the local principal series identifications and convergence. This
module states the estimate and does not prove it.
