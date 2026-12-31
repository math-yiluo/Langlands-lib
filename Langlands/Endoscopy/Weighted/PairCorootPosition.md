# A fixed torus position for the nonsquare coroot class

`CentralizerChart.mem_torusSupport` supplies the fixed torus representative
used for the nonsquare term in Halleck-Dubé, Lemma 16.21, pp. 159–160.
This is a derived calculation for an unramified toral point with one
exceptional root pair. The exceptional value has valuation one. The Levi
roots are stable under their reflections and the given finite group action,
and the order of the ambient Weyl group is invertible. The construction uses
pole coordinates and a centralizer chart aligned with the diagonalizer. It
applies to a class whose chart index equals the image of the specified
coroot at coefficient one, given a nonsquare `RootSquare` value.

`uniformizerUnit` is the image of a ground field uniformizer in the
multiplicative group of the inertia fixed field. The normalized base order
calculation gives it valuation one. Write $a$ for the oriented exceptional
root and $\pi$ for this uniformizer. In `positive_value`, conjugation by the
diagonalizer carries the centralizer cocharacter evaluated at $\pi$ to
$a^\vee(\pi)$. This follows by transporting the coroot through the chart,
identifying evaluation on a unit with the tensor evaluation, and commuting
the inclusion with base change. Taking inverses and using injectivity on
points gives `negative_value`.

The cocycle from `coroot_cocycle` descends via `descend` to a transporter.
Consequently the defect of `transportPosition` at arithmetic Frobenius is
$a^\vee(\pi)^{-1}$ times the defect of the original diagonalizer. In
`integral_defect`, nonsquareness forces Frobenius to move the root value
$z$. The original defect therefore factors as $a^\vee(z)$ times an integral
normal part. Since $\pi^{-1}z$ has valuation zero, the product is integral.
The Frobenius test extends this to every automorphism of the inertia fixed
field over the ground field. The inverse torus representative fixes the
integral Lie target, which verifies the other condition in `fixedPositions`.
