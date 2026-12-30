# Cochains and matching lifts in the relative factor

These comparisons allow the [relative factor laws](WeilZRelativeProof.md)
to be checked at fixed lifts with a common cochain. They use the relative
invariant in Langlands and Shelstad, *On the definition of transfer factors*
(1987), §3.4, p. 26, and the lift rule in §4.4, p. 33.

## Changing the cochain

For two cochains $u,u'$ realizing the same twist, `cochain_difference`
places $d_\sigma=u'_\sigma u_\sigma^{-1}$ in the centre of the simply
connected cover. The twist equations imply that the projection of
$d_\sigma$ commutes with every point of either maximal torus. By
self-centralization it lies in each torus, so `central_coordinate` gives
coordinates for $d_\sigma$ in both preimage tori.

Multiply the two cochains in the witness for $\Delta_{III_1}$ by the
respective coordinates of $d_\sigma$. Centrality gives the equations for
$u'$. The first coordinate is inverted in the relative invariant, so the
extra pair $(d_\sigma^{-1},d_\sigma)$ lies in the antidiagonal kernel.
Thus the same quotient cocycle, dual element and pairing value witness
the new choice. Since the factor uses a selected witness, `change_cochain`
finishes by applying `independence_of_pullback` with `dual_pullback` to
identify the two computed values in characteristic zero.

## Identifying the lift

`unique_lift` compares a lift equipped with a quasi-split choice and its
cover conjugator to any matching lift over the same strongly regular point.
The first lift is strongly regular by [regular_lift](WeilZRegular.md).
Transport by the twist and conjugator gives the centralizer bound at its
quasi-split image and hence strong regularity there. Now
[conjugate_image](WeilZImage.md) gives a conjugator $y$ between the two
quasi-split images of the common endoscopic point.

If $a$ is the projection of the first cover conjugator and $x$ is the
conjugator in the other lift's `IsImage` witness, then
$\psi^{-1}(x^{-1}ya)$ conjugates the first lift to the second. The two
lifts lie in the same fibre, so [eq_of_conj](WeilZRegular.md) gives equality.
