# Finite shift volume under a rational multiplier

For a rational unit $a$ of the finite-dimensional algebra $B$, let $L_a$
be left multiplication after scalar extension. Write $L_{a,\infty}$ for
the real map and $L_{a,f}$ for the finite adelic one. For any additive
Haar measure $dp$ on the finite space and any subset $I$,
`finite_frameShift_volume` gives

$$
dp(L_{a,f}^{-1} I) = |\det_{\mathbb R} L_{a,\infty}|\,dp(I).
$$

The proof adapts the Haar uniqueness argument of
`measurePreserving_of_latticePermutation` to a measurable transversal of
positive finite mass. A continuous additive automorphism preserving the
subgroup pulls the transversal back to another fundamental domain, by
transport of the unique translating element. Comparing the two masses fixes
the scalar relating Haar measure to its pushforward.

Apply this argument to `frameShiftMultiplier` using
`exists_frameShiftTransversal`. The multiplier and its inverse preserve
the rational diagonal by multiplicativity of scalar extension. Pull back
$L_{a,\infty}(C)\times I$, with $C$ the real unit ball, to
$C\times L_{a,f}^{-1} I$. The multiplier is a homeomorphism, so the
pushforward formula holds even for an arbitrary set $I$. The real
change of variables `addHaar_image_linearMap` and cancellation of the
finite positive volume of $C$ give the identity.
