# Descent in the shifted coroot norm

Fix a split Cartan of a finite dimensional complex Lie algebra, a weight basis
$B$ for the adjoint action, and a regular direction $Y$. Let $\rho$ be the half
sum of the positive roots for $Y$. We use $N$ and $D$ from `CorootNorm`.

For any locally finite representation, `IsLowestShifted` means that a highest
weight $\mu$ occurs and minimizes $N(\mu+\rho)$ among the occurring highest
weights. This internal choice of a minimum is adapted to the shifts by
subsets of complementary weights in `VoganLieSubset` when the complementary
weights agree with the compact adjoint weights.

## Changing signs in the half sum

Let $T$ be a subset of the indices of negative roots. Write
$\nu=\rho+\sum_{a\in T}B_a$. For any Cartan element $Z$,
$2\operatorname{Re}\nu(Z)$ is bounded by the sum of all the positive real
parts of the adjoint weights at $Z$. Indeed, a permutation pairing weights
with their negatives lets us add the selected negative roots once and
subtract the opposite positive roots once. Each index then contributes at
most the positive part of its evaluation.

The same upper bound is attained by twice a Weyl translate of $\rho$. Maximize
$\operatorname{Re}(w\rho)(Z)$ over the finite reflection group. Comparing with
$w s_\alpha$ and using the strict dominance of $\rho$ shows that every
positive root is sent to a root with nonnegative real part at $Z$. The
opposite roots have nonpositive real parts. Reindexing the adjoint weights by
$w$ proves the equality. With $Z=D(\nu)$, the pairing inequality now gives

$$
2 N(\nu) \le 2\operatorname{Re}(w\rho)(D(\nu)) \le N(\nu)+N(\rho).
$$

## Strict descent and existence of a minimum

The nonnegative integral values on positive coroots obtained from the
rank one subalgebras in `VoganLieDominant` put $D(\mu)$ in the closed chamber
of $Y$. If $T$ is nonempty and each selected root is strictly negative at
$D(\mu)$, it is also negative at $Y$. In the expansion of $N(\mu+\nu)$,
the cross term with $\mu$ is strictly smaller than for $\rho$, while
$N(\nu)\le N(\rho)$. Thus `corootNormSq_descent` gives
$N(\mu+\nu)<N(\mu+\rho)$. No strict dominance of $\mu$ is required.

For every occurring highest weight, the opposite normalized brackets give
integrality on negative coroots too. Cartan integers give integrality of
$2\rho$ on every coroot. Consequently $4N(\mu+\rho)$ is a natural number.
In a nonzero locally finite representation a highest vector exists by
`highest_of_stable`. Taking the least of these natural numbers proves
`exists_lowestShifted`. Weyl invariance and strict descent then exclude any
such nonempty shift to the Weyl orbit of another occurring shifted highest
weight, as recorded in `IsLowestShifted.no_shift`.
