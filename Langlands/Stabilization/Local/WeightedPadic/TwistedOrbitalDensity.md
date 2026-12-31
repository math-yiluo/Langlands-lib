# Twisted density from all rational orbital integrals

`TwistedOrbitalDensityStatement` is a single-test form of the density principle
in Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§5.5 Remark (2), p. 126. The rational chart and the centralizer and character
conventions come from §2.5, p. 36, and §§4.1–4.2, p. 103. The proof
`twistedOrbitalDensity` uses localization on locally closed orbits.

Let $M$ be a source space over a characteristic-zero nonarchimedean local field
$F$, with admissible character $\omega$. On $G(F)$ write
$B(g,x)=g^{-1}x\theta(g)$. Consider a distribution $T$ satisfying

$$
 T\big(y\mapsto k(gy\theta(g)^{-1})\big)=\omega(g)T(k).
$$

For a fixed compact locally constant test $f$, suppose that at every $x$ with
$\omega$ trivial on the full rational stabilizer there are a subgroup $H$ of
that stabilizer and a compatible orbital measure $\nu$ on $H\backslash G(F)$
such that

$$
 g\longmapsto\omega(g)k(B(g,x))
$$

is integrable on this quotient for every test $k$, and its integral for $k=f$
is zero. Then $T(f)=0$. The explicit choice of subgroup, convergence on all
tests and the freedom to choose witnesses for each $f$ are features of this
formulation. The proposition does not assert existence of these measures or
convergence on the singular locus.

## Proof

Use the left action $g\cdot x=B(g^{-1},x)$. Its orbits are locally closed by
`rationalClassLocallyClosed`, since inversion permutes the acting group.
The rational points form a nonarchimedean group and the continuous character
is locally constant. On a stabilizer, positivity in `Distribution.orbitDensity`
means that the character takes positive rational values. By unitarity these
are all one. Inversion identifies this condition with triviality on the
rational centralizer.

Integrate `weightedRestriction` with `integrateForms` to obtain a distribution
$L$ for each relevant point. For a pullback by $g$ the new integrand at $Ha$
is $\omega(g)$ times the old one at $Hag^{-1}$. The compatible quotient
measure is right invariant, giving covariance of $L$.

The integral kills tests vanishing on the orbit. To prove that $x$ belongs to
its topological support, first use the open mapping theorem on the locally
compact orbit. The image of the open character kernel contains a relative
neighborhood of $x$. Since the stabilizer lies in the kernel, every element
sending $x$ into that neighborhood lies in the kernel. If $x$ were outside
the support, we could take a compact clopen neighborhood $C$ disjoint from
the support with its orbit intersection inside that relative neighborhood.
The weighted restriction of the indicator of $C$ is the indicator of its
preimage in the quotient. The preimage is open and nonempty by continuity of
the quotient orbit map and the identity coset. Its measure is positive by
compatibility and finite by integrability. Thus $L$ detects a test supported
away from its support, a contradiction.

To apply `Distribution.orbitDensity` to the single test $f$, let $R$ be the
intersection of the kernels of all covariant distributions annihilating $f$.
It contains $f$ and every covariance relation. Each $L$ above kills $R$
because it is covariant and kills $f$. The general density theorem now gives
$T(f)=0$.

## Passage to the regular kernel

`twistedDensity_of_singular` proves `TwistedDensityStatement` assuming
`TwistedSingularOrbitalStatement`, the singular descent input motivated by
§5.5 Remark (1). Vanishing of the full regular integrals gives membership
in the neutral normalized kernel by `TraceCriterion.normalized_zero_iff`.
The regular witness is the neutral orbital measure, with the nonzero
discriminant removed. At all other relevant points the singular hypothesis
gives the required witness. This uses `orbit_value` from
`TwistedDensityReduction` and requires no finite-orbit hypothesis.

Finally `trace_eq_zero_of_singular` gives the forward implication of the
tempered trace criterion with that same singular hypothesis. It uses the
normalization equivalence in the other direction and the covariance of
`TemperedOmega.trace` via `trace_eq_zero_of_fullIntegral_eq_zero`.
