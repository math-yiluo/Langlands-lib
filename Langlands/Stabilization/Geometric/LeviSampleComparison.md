# Stable comparison by separate local tests

`LeviSampleComparisonStatement` is a derived criterion for comparing
regular stable sums under induction, in the setting of Arthur,
*A stable trace formula I. General expansions*, §1, pp. 16–22, (1.4),
(1.6) and (1.7). It assumes `LeviMeasureComparisonStatement` and
`LeviSampleProfileStatement` together with all their statement inputs,
including `UnipotentRadicalCellsStatement`.

Fix a `PlaceIntegral` $D$, regular normalizations on both sides and Haar
families $P,Q$ matching the respective distribution bases. Assume a
complex linear map from target to source tests represents the integration
of $D$ on the entire domain and satisfies `AdjointIdentity`. Assume the
source test space satisfies `ApproximatesSmooth` and that each of its
tests is smooth on the domain with compact support modulo the central
torus.

For any regular stable classes $\delta,\epsilon$ satisfying `MeetsAmbient`
a sample profile exists. For each such profile $(\alpha,\beta,t)$ say
that $l\in\mathbb C$ compares the sums if, for all tests $f,g$ in the
constant term relation, the source regular stable sum at $\delta$ on $g$
equals $l$ times the target regular stable sum at $\epsilon$ on $f$.
Then

$$
l\text{ compares the sums}\quad\Longleftrightarrow\quad
\forall b\in\delta.\mathrm{orbits},\quad
\alpha l=\beta\prod_s t(b,s).
$$

Such an $l$ exists exactly when the product is independent of $b$.
Suppose in addition that for each place $s$ the value $t(b,s)$ depends
only on the local ordinary projection of $b$ at the corresponding source
place. Then existence of $l$ is equivalent to constancy of $t(b,s)$ in
$b$ separately for every $s$.

Finally, take a family of source regular stable classes such that
vanishing of their sums forces a test to be stably null. Suppose every
class in this family admits a target class satisfying `MeetsAmbient` and a
sample profile constant in $b$ at each place. Then for every target part
$p$, `StableRestriction` at $p$ is equivalent to `SupportedAt` there.
The support condition means that induction of each source unipotent
class vanishes off $p$. Stable restriction also requires that every
stably null target test have a stably null constant term.
