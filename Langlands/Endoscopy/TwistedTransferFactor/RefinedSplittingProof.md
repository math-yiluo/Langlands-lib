# Proof of the refined splitting invariant

`refinedSplitting` proves [RefinedSplittingStatement](RefinedSplitting.md). Choose a [path](SplittingDecompositionProof.md) for every pair of frames and Galois element. By Galois equivariance of the Tits section, [composition](SplittingCompositionProof.md) gives the cocycle identity for the values at $(X,X)$. Uniqueness of each path implies that the resulting cocycle $z_X$ satisfies `X.IsDiagonal`. Evaluating any other diagonal cocycle on the chosen paths gives the same function. It is locally constant by the decomposition result and fixed by the [pointwise formula](SplittingPathProof.md).

For the ordinary splitting formula take the conjugating element and the torus isomorphism of $X$, and the Weyl label, Tits representative and torus coordinate of each diagonal path. The canonical representative is a Tits element by `titsAction`. The [diagonal comparison](SplittingFormulaProof.md) identifies its inversion product with the ordinary torus part, so the ambient path formula gives `IsSplittingCocycle`.

Let $t$ be the value of the path from $X$ to $Y$ over the identity. This point is fixed under the twist. The path from $X$ to $Y$ over $\sigma$ can be evaluated by composing the identity-element path with the diagonal at $Y$, or by composing the diagonal at $X$ with the identity-element path. Equating the two products gives
$$
t z_{Y,\sigma}=z_{X,\sigma}\,\sigma(t),\qquad
z_{Y,\sigma}=t^{-1}z_{X,\sigma}\,\sigma(t).
$$
Thus $t$ witnesses `FixedBoundary` for the change of frame.

For the supplied model $j:S\to T$ of the fixed torus, [fixed cocycle descent](FixedCocycleProof.md) gives a locally constant lift $w_X$ with $j_*[w_X]=[z_X]$. The ordinary cocycle formula above therefore proves `IsSplittingInvariant` for the image. Since $t$ is fixed, the fixed coboundary criterion identifies the classes of any two lifts, even for different frames. Applied to the same frame this yields uniqueness, and applied to the lift constructed for each other frame it gives independence.
