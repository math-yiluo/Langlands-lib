# Existence of nondegenerate limits in split rank at most one

Let $G$ be connected of split rank at most one. Fix a compact Cartan, a
positive system $\Delta$ and a dominant singular parameter $\lambda$.
Suppose that $\lambda-\rho_\Delta$ is analytically integral and that
$\lambda$ pairs nontrivially with every compact simple root of $\Delta$.
Then `nondegenerateLimitExistenceRankOne` gives an irreducible unitary
Hilbert representation that is a limit of discrete series for these same
data. This proves `NondegenerateLimitExistenceRankOneStatement` with the
Hilbert space universe independent of the ambient algebra and group universes.

The proof supplies the three inputs of
[`nondegenerateLimitExistenceRankOne_of_blattner`](StrictRegularSeedFromBlattner.md).
First, `integralBlattnerConstructionReduction` combines the compact Cartan
fundamental series `compactCartanFundamentalSeries` with the unitary bound
`unitaryCoinvariantBound` and the translation of Jacquet weights
`jacquetWeightTranslation`. This gives Blattner models with strict
coinvariant inequalities on integral covers. Second,
`compactCartanIntegralCover` provides the covers from which the reduction
descends the models to $G$. Third, `blattnerCartanTrace` gives the compact
Cartan trace formula used to realize the regular parameter by a discrete
series with the required lowest compact type and strict inequalities.

The [translation argument](NondegenerateLimitFromStrictSeeds.md) inside
this reduction starts at $\lambda+2\rho_\Delta$, which is regular in the
prescribed chamber. It tensors with the finite-dimensional representation
of lowest weight $-2\rho_\Delta$ and takes the generalized central
eigenspace for $\lambda$. Multiplicity one and the primary property of
round trips give irreducibility. The strict inequalities at the regular
parameter yield unitarizability after translation, and globalization gives
the desired representation.
