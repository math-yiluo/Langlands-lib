# From the Jordan factors to the Lie coordinate

`pinnedLogarithm` proves [`PinnedLogarithmStatement`](PinnedLogarithm.md)
by applying `pinnedLogarithmOfJordan` to `localExponential`,
`jordanLogarithm` and `jordanUnit`. The realization in the chart places
the semidirect product in the field universe, so the last two results
apply with that universe for the target group. The choice of chart and
its order bound are retained throughout.

`pinnedLogarithmOfJordan` reduces `PinnedLogarithmStatement` to the graph
bijection `LocalExponentialStatement`, the connected fixed group comparison
`JordanLogarithmStatement` and the unit comparison `JordanUnitStatement`.

Use `pinnedDecomposition` to recover the commuting factors $\xi,g$. The
inverse exponential graph gives $Y$ with $\exp(Y)=g$. Any other pair gives
the same $\xi,g$ by uniqueness of the group decomposition, then the same $Y$
by uniqueness of the inverse graph. Exponential naturality under conjugation
and conjugation of the group factors give the assertion for the inverse
adjoint action.

If the original coordinate is in the Levi, write $g=m(y)$ by restriction
of the group factors. The closed embedding of rational Levi points reflects
convergence of the powers, so $y$ is topologically unipotent. Apply the graph
bijection in the Levi using the inherited bound. Naturality carries the
resulting logarithm to $Y$, and injectivity of the Levi inclusion followed
by uniqueness of its logarithm proves uniqueness in the Levi.

For a `CentralizerPoint`, the chart action at its underlying point is the
composition defining its fixed group. The open inclusion of the identity
component gives `IsConnectedFixed`. In general, the connected fixed group
comparison provides the logarithm, its ambient exponential graph and the
stabilizer equivalence. Apply `hyperspecialExponential` in the ambient group
to test the lattice.

When $\xi$ is integral, the unit comparison gives support and the indicator
for one reductive intersection model. To pass to any other such model,
apply exponential naturality to the inverse adjoint translate of the
logarithm. It is topologically nilpotent, and `hyperspecialExponential`
identifies both lattice tests with membership of the same exponential in
the common integral subgroup. This proves equality of indicators without
requiring equality of the full lattices.
