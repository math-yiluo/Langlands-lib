# Ordered contraction in the coordinates of the inducing blocks

This module combines [ordered descent](ProperPairCover.md) with [induction in matrix coordinates](ProperInducingBlocks.md) for the local comparisons of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §§1.6 and 1.10.

Fix a coefficient field $E$, a chart $U$ for the catalogue units and topological group isomorphisms $\iota_n$ from the given general linear groups to $\mathrm{GL}_n(E)$. For a removed block $b$ of size $n$, the weight in `PairIntegrals` uses the character

$$
 g\longmapsto \eta\bigl(U(\det(\iota_n(g)))\bigr)
$$

from the changing factor. `UnitChart.det` gives this expression for the twist of `U.single`. `FactorPair.weight` changes the two single-block coordinates, with the equality of sizes supplied by the catalogue, and applies this weight between the changes. `PairIntegrals` asks for the two normalized slices, orbital identities with this weight, descent of the upper cuts and realizations of the two matching conditions.

`MatrixPairs` asks for one aligned placement at each representative with non-simple sides. For each realization of the changing factor on that side, it requires the integrals and the connected `TopTests` at full standard degree and class zero. `MatrixPairs.aligned` adds the block twists in these coordinates to form `PairComparison`. Its matching proof uses `FactorPair.theta_weight` to contract the two GL characters.

In `LocalSystem.proper_matrix_descent`, determinant and twist compatibility at the supercuspidal level and coherent centered quotients **for the given operators** yield both the induction catalogue and all the needed twists by `induction_twists`. This supplies the inputs of `proper_pair_descent` together with smaller word packets, non-temperedness, principal contraction, the ordered comparisons, simple-side geometry and the ordinary induction trace formula.

`proper_matrix_samples` applies `proper_samples` at a fixed positive presentation. Its string models are recovered by forgetting the coordinate condition on the same centered quotients. Under the stated assumptions on pure and smaller packets, ordered lifts, reflections, charts and the two induction trace formulas, a proper packet with the given section values exists exactly when the section level tests and simultaneous flip samples hold. The result is conditional on the indicated analytic and representation-theoretic inputs, including the orbital identities. No identification of newly chosen matrix labels with preassigned representations is used.
