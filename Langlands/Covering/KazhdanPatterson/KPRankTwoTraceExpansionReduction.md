# Spherical powers from polynomial comparison in rank two

`kpRankTwoTraceExpansion_of_polynomialTrace` proves
`KPRankTwoTraceExpansionReductionStatement`. The hypothesis is
[the polynomial trace comparison](KPRankTwoPolynomialTrace.md) and the
conclusion is [the moment expansion](KPRankTwoTraceExpansion.md). The
argument keeps the supplied quotient measure, all local Haar measures,
the compatible topologies and both the covering and auxiliary indices
of the polynomial comparison.

## Identifying a local lift

At a coincidence of spherical coordinates `KPOutsidePrincipalPair` gives
the two actual local models. The ordinary model is the irreducible
principal series formed from the two power parameters of the irreducible
genuine one. `KPOutsidePrincipalPair.globalLift` uses the twisted diagonal
law of this pair. The untwisted cocycle has the same values by
`kpFinitePlaceTwistedCocycle_apply` since the determinant twist is zero.
The local Hilbert pairing is the inverse arithmetic pairing, and the
roots of unity of the number field give a primitive root in the
completion. Thus `KPPrincipalSeriesCharacter.isKPCharacterLift_rankTwoTransfer`
applies with `kpCoverInducedCharacterFormula`. The paired models already
carry the isotypy and local component assertions and the required
homeomorphism, so this gives `IsKPFinitePlaceGlobalLift` in the specified
completion models.

## Moment calculation

`KPRankTwoPolynomialTrace.toExpansion` works for abstract test spaces.
At each outside place $w$ use the polynomial $P_w(X)=1-(X-t_w)^2$ for the
distinguished coordinate $t_w$. Its values $h_{iw}=P_w(x_{iw})$ belong to
$[0,1]$ and equal one exactly at a coordinate coincidence. This gives the
local implication above and transports the cofinite Euler polynomial
implication for the auxiliary indices.

For fixed matching tests let $c_i$ denote all the signed coefficients and
$b$ the distinguished nonzero scale. For a finite outside set $T$ and
$k\ge 0$, insert $R_w=P_w^k$ into the comparison. The additional
polynomial variable at $w_0$ still ranges over every real polynomial.
[Discrete cancellation](KPSphericalPolynomialBound.md) applies with the
atomless majorant for this tuple. It sums over all fibres at $w_0$ and
leaves

$$
 \sum_i \left(\prod_{w\in T} h_{iw}\right)^k c_i = b q(f).
$$

The sum is unconditional, including at $k=0$. No restriction to a particular
joint outside eigensystem occurs. In `KPTracePowerMoments` take the zero
measure and both integrand functions zero, uniformly in $k$.

For the profile take $\psi(y)=b$. Given $g$, multiply every coefficient by
$r=\int g(y)\cdot 1_{\mathbb C}\,dy$. The covering weights are thus fixed
before the finite tests. Pulling $b$ through the integral gives
$r b=\int g(y)\cdot\psi(y)\,dy$. This scalar argument works for every
prescribed smooth compactly supported profile on the positive half-line.
It only needs one detecting coefficient from the direct comparison. The
construction of that coefficient with the singular orbit restriction, the
comparison of continuous terms and the global discrete spectral expansion
remain requirements for a trace formula proof of the hypothesis.
