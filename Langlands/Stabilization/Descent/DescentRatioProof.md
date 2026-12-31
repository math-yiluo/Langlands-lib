# The inverse pairing and the transfer sum

`descentRatio` proves [DescentRatioStatement](DescentRatio.md), the calculation
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.6.9, pp. 857–862, through the reduction just before (7).
It assumes the parameterization $e$ of the fibre, the comparisons for pairs
of indices, `DescentRootsStatement` and the description of $Q_0$ as the
annihilator of the homogeneous subgroup $P_0$.

## Comparing two indices

Write $c_j=\mathrm{dual}(e(j))$ and $q=(V_S,t)$. In `imp_limit` the varying
part of the auxiliary pairing is a continuous character evaluated on a
perturbation tending to the identity. Its value therefore tends to one.
Compatibility identifies the pairing on the fixed lift of $q$ with $c_j(q)$.
Since `Imp.value` inverts the product, its limit is $c_j(q)^{-1}$.

In `quotient_limit` the factors outside $V$ have the unprimed term in the
numerator as in (2). Each quotient is eventually one by `match_outside`, so
the finite product tends to one. The root quotient tends to one by (4).
The remaining quotient in (6) has the primed `imp` factor in the numerator
and the unprimed one in the denominator, as evaluated on p. 862. Multiplying
the limits and using the eventual factorization gives a second limit for
`localRatio`. Uniqueness along the nontrivial filter gives

$$
\frac{\delta_{j'}}{\delta_j}=\frac{c_{j'}(q)^{-1}}{c_j(q)^{-1}}.
$$

## Translating the fibre

Fix $j\in J$. The equivalence `fibre_translate` takes $p\in P_0$ to $p e(j)$
and takes a fibre element $y$ back to $y/e(j)$. The two projections of the
quotient are trivial because $y$ and $e(j)$ have equal projections. Each
inertia condition is membership in a subgroup, hence survives both
multiplication and division. Composing with $e^{-1}$ gives $E:P_0\simeq J$.
Multiplicativity of `dual` cancels $c_j(q)$ in the ratio, so for
$\chi(p)=\mathrm{dual}(p)(q)$ we have

$$
\frac{\delta_{E(p)}}{\delta_j}=\chi(p)^{-1},\qquad
\Delta=\sum_{k\in J}\delta_k=\delta_j\sum_{p\in P_0}\chi(p)^{-1}.
$$

## Detecting the annihilator

For the inverse character sum $S$, left multiplication by any $y\in P_0$
permutes the summands, giving $\chi(y)^{-1} S=S$. If $\Delta\ne0$, the
index set is inhabited because the empty sum is zero. Choosing $j$ then
gives $S\ne0$, and `sum_detects` cancels $S$ to deduce $\chi(y)=1$ for
all $y$. This is precisely the given test for $q\in Q_0$.

Conversely, if $j\in J$ and $q\in Q_0$, every summand in $S$ is one. Thus
$\Delta=\delta_j |P_0|\ne0$ since $\delta_j$ is a unit and $P_0$ contains
the identity. The rational realization argument beginning at (7) is separate.
