# Root valuation strata in the quotient

Goresky–Kottwitz–MacPherson, *Codimensions of root valuation strata*,
§§7.1–7.3, pp. 15–16, describe a stratum in the quotient as the image
of a twisted Cartan stratum. Set $\ell=\operatorname{ord}(w)$ and
$t=u^\ell$. In the usual tame application $\zeta$ is a primitive
$\ell$-th root of unity. We record the orders $m_i$ of the roots in
$u$, so the corresponding valuations in $t$ are $m_i/\ell$.

`toralArc y` evaluates functions on the Cartan at the series with
coefficients $y_j$. The set `rootStratum F w ζ m` consists of quotient
arcs in the generators $F$ whose values on every invariant, after
substitution of $u^\ell$ for $t$, agree with those of some such
series in the twisted Cartan stratum. This description does not
require a basis of the twisted Cartan.

`RootStratumImageStatement` gives the coordinate version over an
algebraically closed field in good characteristic for a reduced root
datum. For a lattice basis and a twisted basis $E$, any polynomial
map $g$ satisfying `E.IsTwist` realizes the stratum as the image of
`E.sourceArcs` under evaluation. Each fibre on this set of arcs is
finite. The finiteness assertion concerns equality of entire series.

`StratumDiscriminantStatement` records the order calculation of
§8.1, pp. 17–18, also used in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §5.7, p. 102. The full discriminant pulls back to
the product over all roots. Thus it is nonzero on each arc $a$ of the
stratum and its order satisfies
$$
\ell\,\operatorname{ord}_t \mathfrak D(a)=\sum_i m_i .
$$
