# From compact-test estimates to regularity on an elliptic Cartan

The proof of `compactCartanInvariantIntegralOfTestEstimate` uses the
order-zero estimate twice. It supplies both an integrable majorant on
each regular orbit and a uniform bound for the values of the invariant
integral on the whole regular set.

## Convergence at a fixed regular element

Fix a regular point $x$ on the cover and write $\psi$ for conjugation of
its projection by representatives of the left quotient. Take the finitely
many seminorms in the estimate for the empty word. By
[`exists_sphericalXiWeight_majorants`](SchwartzWeightMajorants.md) there
are $r\geq 0$ and increasing nonnegative compactly supported tests $f_j$
with these seminorms uniformly bounded and
$\Xi(1+\sigma)^{-r}\leq\sup_j f_j$.

Each $f_j\circ\psi$ is integrable. Indeed,
[`exists_isCompact_cartanConjOrbit_support`](CartanOrbitalContinuity.md)
applied to the singleton consisting of the projection of $x$ bounds its
support by a compact set, and the quotient measure is regular. Positivity
and the absence of real roots give

$$
|F_{f_j}(x)|=|\Delta(x)|\int f_j\circ\psi\,d\nu .
$$

The bound on the left is independent of $j$, and $|\Delta(x)|>0$.
Monotone convergence now proves integrability of the spherical weight
along this orbit. This is the majorant argument of
[CompactCartanOrbitalConvergence](CompactCartanOrbitalConvergence.md)
with the compact-test bound and direct support control at every regular
point.

The order-zero seminorm with exponent $r$ times this weight bounds the
absolute value of any Schwartz function on the orbit. Integration thus
commutes with subtraction, and the integral of a difference tends to
zero when its seminorm tends to zero. This identifies the pointwise
limit of invariant integrals at $x$.

## Smooth extension

The [compact approximation theorem](SchwartzCompactApproximation.md) supplies a sequence in the
Schwartz space with compact support. Regard each term as an element of
`schwartzSubmodule d`. For each pair of derivative words and nonnegative
exponent, continuity of `ENNReal.toReal` at zero gives convergence in the
corresponding real seminorm. Invariance of a seminorm under negation reverses
the subtraction order. This translates the density assertion in Wallach,
*Real Reductive Groups I* (1988), 7.1.1, Theorem (1), p. 227, into the form
used in [`extend_test_bounds`](CartanTestCompletion.md).

For compactly supported tests on the group the derivative estimates
correspond to Wallach, §§7.4.5–6, pp. 246–247, and the
[smooth extension](CompactCartanTestExtensionProof.md)
across compact walls corresponds to Bouaziz, *Intégrales orbitales sur les
groupes de Lie réductifs* (1994), §3.2, condition I2, pp. 579–580.
The estimates applied to differences give uniform Cauchy bounds for every
derivative on the regular set. By density these bounds hold for the smooth
extensions wherever all noncompact imaginary roots are regular. Passing to
the limit there gives the extension for the Schwartz function. Its restriction
gives regular smoothness, and the derivative bounds hold for every smooth
representative because the regular set is open. The length vanishes on the
elliptic Cartan, so the factor $(1+\sigma)^r$ is one.
