# Integral toral vectors and the chart apartment

This module states two single-group inputs to the apartment part of
`FacetSubgroupCarryStatement`. They separate the recognition of an absolute
apartment from rational conjugacy in the subgroup. This is an internal
formulation motivated by the chart interpretation of Waldspurger's descent
in `FacetPositionDescentInputs`. The two criteria are not quoted results
from Waldspurger. Neither is proved in this module.

Write $K=F^{\mathrm{sep}}$, $p=\operatorname{char} k$ and $\nu$ for the
valuation on $K$ normalized over $F$. In a chart $C$ let $B_C(v,d)$ be the
set defined by `C.splitBound v d`, and put

$$
  H_C=\{C.\mathrm{expand}(X,0)\mid \nu(X(\chi))\geq 0
                  \text{ for all }\chi\in D.X\}.
$$

Both statements assume the bound `WaldspurgerGood N p`, the rank bound
$\operatorname{rank}(D.X)\le N$ and normalization by words.

## Absolute detection

`FacetToralDetectionStatement` concerns an arbitrary rational-valued toral
point $v$ and an arbitrary $z\in C.G(K)$. If
$\operatorname{Ad}(z)H_C\subseteq B_C(v,0)$, it asserts that some
rational-valued toral point $w$ satisfies

$$
   \operatorname{Ad}(z)^{-1} B_C(v,d)=B_C(w,d)
   \qquad(d\in\mathbb Q).
$$

The test is necessary since $H_C\subseteq B_C(w,0)$ for every $w$.
Its proposed sufficiency comes from the integral torus action by Lie
brackets. If the filtration splits along the toral part and root lines,
the depth inequalities for brackets and the sum of the root depths are
the hypotheses used in `SubsystemMotion.exists_toral_of_root_inequalities`
in `FacetRootSlopes`. The detection statement asks for existence of $w$
without any prescribed character heights.

## Rational descent

`Chart.HasTamePresentation` describes a filtration $L_d$ by a finite family
of $K$-linear forms $f_j$ and rational shifts $q_j$ with $p$ prime to each
denominator. For every $Y$ fixed by the subgroup fixing `B.tameField`, all
$f_j(Y)$ must belong to `B.tameField`. For every geometric vector $Y$,

$$
   Y\in L_d \quad\Longleftrightarrow\quad
   \nu(f_j(Y))\ge d-q_j\quad\text{for every }j.
$$

This form of the hypothesis is preserved by precomposition with any
Galois-equivariant linear map. In particular, the forms may be redundant
when a chart filtration is restricted to a Lie subalgebra.

In `FacetToralDescentStatement` the chart $M$ realizes a transport and its
torus contains a maximal split torus (`M.MaxApartment`). Suppose $v$ takes
values with denominators prime to $p$ on the entire character lattice.
Given $a\in M.G(K)$ set
$L_d=\operatorname{Ad}(a)^{-1}B_M(v,d)$. Assume this filtration is stable
under the absolute Galois group and has a tame presentation. The assertion
is that there exists $m\in M.G(F)$ with
$\operatorname{Ad}(m^{-1}) H_M\subseteq L_0$.
The geometric point $a$ may be defined over a wildly ramified field.
The separate presentation hypothesis records the tame information about
its filtration that survives restriction from the ambient chart. The
conclusion is the toral test one would obtain by descending the point of
the reduced building and moving it to the apartment of the maximal split
torus. It requires no choice of a point in the central directions.
