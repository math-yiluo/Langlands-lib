# The deformed sum of twisted unit integrals

`UnitDeformationStatement` concerns the sum defining the value at a
singular point in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.5, pp. 194–196. It connects the signed
weight calculation of `LeviWeight` with the outer descent and limit
calculation of `OuterFiber` and `OrbitAssembly`. See Arthur, *The local
behaviour of weighted orbital integrals*, §5 (5.5)–(5.7), pp. 248–249,
and §6 (6.1)–(6.5), pp. 250–254. This module gives two conditional
statements without proofs.

## A common orbit

`UnitDeformation` specifies a moving orbit $P$ on the twisted space, a
twisted unit $U$, and a single quotient measure on $Z\backslash G$. The
ambient Haar measure gives the compact level mass one. The character is
trivial there and on the stabilizing subgroup $Z$. The test is the
characteristic function `U.test`. The external scalar is required near
one in general position to be the square root of the normalized absolute
discriminant of the specified linear action $\sigma_h$. Its identification
with the action of the moving point is part of an application.

Fix the root set $\Phi$, Levi space $a$, root list $\alpha$, characters
$\chi$ and multipliers $c$. For each intermediate Levi space $L$, the
coefficient $k_L$ is the signed basis sum for the normal space
$a\cap L^\perp$ with directions obtained by projection to $a$. The empty
basis gives the diagonal coefficient. The corresponding $J_L$ is
`twistedUnitIntegral` on the common orbit with height $T_L$. Each $T_L$
lies under $H$ in the sense of `HeightsUnder`. The negatives of these
families are positive orthogonal and the intermediate weights are left
$Z$ invariant. On the nonzero test locus the weight of $P$ is required
generically to be the modification of $H$ by the symmetric logarithmic
parameters `parameters χ c h`.

`UnitIntegralComparisonStatement` assumes eventual integrability of the
intermediate integrands and asserts the generic identity

$$
\sum_L k_L(h)J_L(h)=P.\mathrm{integral}(M.\nu,h).
$$

Indeed, multiply `SignedLeviStatement` by the common test and character,
integrate the resulting finite sum, and multiply by the common discriminant
factor. There is no division by a coefficient or by a test value.

## The limit of the sum

Fix a finite indexing type and coefficients $k_i$. The set `unitTerms`
consists of families $J_i$ for which a common orbit as above, with
`MovingOrbit.Outer` data, gives these coefficients and values in general
position after reindexing. The intermediate integrands must be eventually
integrable. A scalar such as a fixed component factor can act on the
whole family by passing to the complex span.

Under `SeparatesConstants` in characteristic zero, `UnitSumStatement`
asserts that for every family in this span, $f(h)=\sum_i k_i(h)J_i(h)$
converges in general position to its `limUnder` and has `CompactValue` at
that limit. For one orbit, the first statement and `OuterFiberStatement`
give generic equality with a finite combination of `correctedTerms`.
For fixed coefficients the sum depends linearly on the family. Thus
`AssemblyLimitStatement` applies to the entire sum. Neither convergence
of each weighted summand separately nor the existence of the geometric
input data is asserted.
