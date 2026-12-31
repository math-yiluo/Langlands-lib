# Reference value of the unramified transfer factor

`Reference` and `UnramifiedParameters` take geometric data with the [torus correspondence](../../TransferFactor/ToralRelativeStatements.md). The inertia conditions are separate. `ReferenceStatement` itself works with abstract relative terms and does not quantify over geometric data.

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue* I.6.2–I.6.3,
pp. 158–164, construct a match in the hyperspecial sets. For the diagram and
choices there, the extra factor is one. The absolute factor **without** the
discriminant quotient thus has value $\Delta_{II}$ at that match. This
normalization matters even when both ambient measures give the levels mass one.

## Coordinates and root data

`NRIntegral` takes the subgroup of unramified integral points of the given model,
transports coefficients by an isomorphism of the separable and algebraic closures,
and tests the resulting subgroup on points of the geometric base change.
`Reference` uses one such isomorphism throughout. It requires a rational match at
both levels. The two origins, conjugators and torus coordinates in its geometric
diagram must be integral over the maximal unramified field, and the connected
centralizer torus must split there. `RootUnit` tests integrality of both an
element and its inverse. The $a$-data are units. On the root fields the
$\chi$-data are trivial on asymmetric roots and trivial on units on symmetric
roots. `UnramifiedParameters` requires the chosen cocycle to be trivial on
inertia, the endoscopic group extension to contain the canonical inertia, and
the auxiliary embedding to preserve it in the chosen matrix coordinates.

These are tests extracted from the construction. They do not construct a
compatible pinning, specify the geometric splitting classes or pairing cycles,
or imply that an arbitrary diagram satisfying the tests gives the MW normalization.

## Scalar comparison

`ReferenceStatement` isolates the algebraic calculation used with such a match.
It works for any supplied relative terms $P$ agreeing with `B.relative` in the
prime convention. Given any match $o$, there is a factor system $C$ with the
same relative data and unique absolute function satisfying the prescribed ratios
and $C(o)=P_{II}(o)$. At a second match $t$ the same normalization holds precisely
when
$$
 P_I(t)P_{III}(t,o)=P_I(o),
$$
where $P_I$ denotes the value of the corrected splitting term. Indeed the prime
relative product is the ratio of second terms divided by the product of the
splitting ratio and the third term. The scalar $P_{II}(o)/B(o)$ multiplies
each raw transfer sum, including the empty sum. The geometric triviality of the
pairing in MW I.6.3 and the existence of a reference match are separate issues.
