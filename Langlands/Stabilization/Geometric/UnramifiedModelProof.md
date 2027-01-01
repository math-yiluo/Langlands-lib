# Reductive integral models by unramified descent

`Langlands.Stabilization.Conventions.unramifiedModel` proves
[`UnramifiedModelStatement`](UnramifiedModelStatement.md). Let $K$ be the
local field, $E$ its inertia fixed field and $R$ the valuation ring of $E$.
The quasi-split hypothesis supplies connected reductivity and hence the
affineness used to talk about a pinning.

Apply `groupUnramified.exists_reductive_model_of_pinned` from
[the descent reduction](UnramifiedModelReduction.md). This uses the split
maximal torus over $E$ to supply a Galois-compatible pinning $P$ of $G_E$.
The remaining goal is to give a reductive model over $R$ whose integral
image in $G_E(E)$ is stable under every $K$-automorphism of $E$.

Choose an [integral realization](../../GroupScheme/IntegralModel/PinnedRealization.md)
$D$ of the split pinning of $P$ by `nonempty_integralRealization`. For each
field automorphism, `GaloisCompatiblePinningData.compatibleAction` describes
the action in the coordinates of $D$ by coefficient conjugation followed
by a pinned automorphism. The
[stability theorem](../../GroupScheme/IntegralModel/PinnedIntegralStability.md)
`D.hasStableUnramifiedModel` applies to these equations. It uses the same
model for all field automorphisms and lifts the pinned automorphisms to
integral sections. This supplies exactly the stability required for descent
to the valuation ring of $K$.
