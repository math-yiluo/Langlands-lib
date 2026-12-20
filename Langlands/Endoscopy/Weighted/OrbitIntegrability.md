# Integrability of the intermediate Levi weights

`Unramified.OrbitIntegrabilityStatement` states a consequence of the
polynomial coordinates for the modified heights on one orbit chart.
The original Levi terms are then separately integrable near one on the
generic locus, and their signed sum agrees there with a linear combination
of radical terms. This is a derived step in the use of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.2 (3),
pp. 187–189 and II.1.5, pp. 194–196. Compare Arthur, *The local behaviour
of weighted orbital integrals*, (5.5)–(5.7), pp. 248–249 and (6.4)–(6.5),
pp. 252–254. The module states three assertions and gives no proof.

## Finite products on the support

At a fixed central point $b$, `ExpansionAt k w b` expresses $w$ as a linear
combination of ordered products of at most $k$ logarithms of the vector
norms `C.values`. Each slot in `padded` contains either a logarithm or
the factor one. Coefficients are independent of all integration variables.
The equality is required only where the pulled back test is nonzero, almost
everywhere successively in $y,x,n$.

`ExpansionIntegralStatement` says that in characteristic zero, for fixed
$k$ and all sufficiently close generic $b$, **every** such $w$ satisfies
`IntegrableAt`. Indeed, removing the empty slots gives the products of
`OrbitProductsStatement`, including the empty product. There are finitely
many tuples, so one neighborhood suffices. After multiplication by the test,
linearity of integration and almost everywhere congruence apply at each of
the three successive integrals. This requires no uniform bound on the
coefficients as $b$ tends to one.

## Recovering the original heights

`IntermediateExpansionStatement` uses `A.HasCoordinates` for the modified
heights. For each parabolic of an intermediate Levi center $L$, choose a
regular vector defining it and an extending chamber of $a$. By `HeightsUnder`,
the original height for $L$ is the projection of the original height for
this chamber. Undoing `modified` adds a vector depending only on the chamber
and $b$. Project the logarithmic expression, including the common translation,
and encode that additional vector by a slot with argument $\exp(1)$.
Positivity of the negative intermediate heights supplies the family condition
for `ChamberWeight.LogStatement`. The resulting product length is the
dimension of `relativeSpace Φ L.val`, even when that dimension is zero.

`ChartReductionStatement` combines these conclusions over the finite set of
Levi centers with `OrbitReductionStatement`. The common coordinates used to
reduce the signed sum still have coefficients independent of $b$. The
conclusion gives `GenericEq` with an element of the complex span of
`radicalTerms` and retains the individual integrability assertions. It
assumes the orbit chart and coordinate identity and does not construct them.
