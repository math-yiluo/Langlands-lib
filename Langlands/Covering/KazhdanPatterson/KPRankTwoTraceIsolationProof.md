# Isolating the rank-two cuspidal trace

`kpRankTwoTraceIsolation` proves the [isolation implication](KPRankTwoTraceIsolation.md).
Its input is the full [moment expansion](KPRankTwoTraceExpansion.md),
including the bounds on the multipliers and the convergence assertions.

## Two limits

Fix a finite set $T$ of outside places containing $w_0$. Write
$r_i=\prod_{w\in T}h_{iw}$. Each $r_i$ lies in $[0,1]$ and is one
exactly when every factor is one. Indeed, any smaller factor bounds the
product from above. Thus $r_i^k c_i$ tends to the coefficient restricted
to the indices passing all these tests. The moment at $k=0$ gives
summability of the coefficients, so $\lVert c_i\rVert$ dominates the
series. On the integral side $u(x)^k d(x)$ tends to zero almost everywhere
and is dominated by $\lVert d(x)\rVert$. Dominated convergence on both
sides gives the required sum for this finite set.

`KPTracePowerMoments.hasSum` then takes the limit over finite sets ordered
by inclusion. For an index failing even one test, the indicator vanishes
as soon as the finite set contains that place. Otherwise it is always
one. The same summable majorant applies. The finite-set sums are eventually
constant since eventually $w_0\in T$. Reindexing by the subtype gives
`HasSum` on the simultaneous level set.

## Selecting the cusp

`exists_detecting_profile` finds a smooth real function $g$ of compact
support in $(0,\infty)$ with $\int g(x)\psi(x)\,dx\ne0$. If all such
pairings vanished, the fundamental lemma for smooth test functions would
make $\psi$ zero almost everywhere on that ray. Continuity and
$\psi(0)\ne0$ give a nonempty open subset of the ray where it is
nonzero, contradicting positivity of Lebesgue measure on open sets.
Choosing $g$ before the finite tests fixes both the nonzero scalar and
the covering weights.

`KPRankTwoTraceExpansion.isolate` excludes every extra linear index from
the simultaneous level set. Such an index would give equality of Euler
polynomials off a finite set, and cuspidal spectral rigidity would identify
its isobaric datum with the distinguished one, contrary to the expansion.
The remaining indices form a subtype of the covering family. Each
satisfies the outside lift condition at every place outside $V$.

## Matching on the full covering group

Keep the measures and restrict the spaces, representations and weights
to this subtype. At each place of $V$ project the given covering test to
its anti-genuine part. A primitive root persists in the completion, so
the local group of roots of unity has order $n$. Expanding the projection
therefore gives precisely the finite average used by `KPRankTwoMatching`.
The projected pair satisfies the input orbital identities. Each retained
irreducible isotypic component is genuine by
`kpFinitePlace_genuine_of_isotypic`. Hence `distribution_antiGenuineProjection`
preserves its character on each test, giving the desired sum for the
original pairs.
