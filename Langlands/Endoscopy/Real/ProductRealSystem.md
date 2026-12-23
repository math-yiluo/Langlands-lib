# Cover coefficients for different positive systems

For a compact Cartan and positive systems $P,Q$, `switchCover` is the
homomorphism from the $ρ$-cover for $P$ to that for $Q$ given by
`rhoCoverTransferMap`. It preserves the base coordinate and multiplies
the covering coordinate by the product of root characters over $Q\setminus P$.
This product is the continuous character `rhoShiftCharacter`. The inverse
is the same construction with $P,Q$ exchanged, by
`rhoCoverTransferMap_rhoCoverTransferMap`.

Suppose a function $Θ$ has numerator coefficient $a$ at a cover character
$η$ for $P$. The theorem `coefficient_switch` gives the coefficient
$(-1)^{|Q\setminus P|}a$ at $η$ precomposed with the inverse transfer on
the $Q$-cover. Indeed, carry the other terms of an expansion across by
the same precomposition. Injectivity preserves their distinctness from
$η$, continuity is preserved, and inverse transfer preserves the regular
locus by `rhoCoverTransferMap_mem_rhoCoverRegularSet`. Multiplication by
the sign in `weylDenominator_rhoCoverTransferMap` gives the transported
expansion on this locus.

For a frame over $P$, `ellipticCharacter_switch` and `weightLift_switch`
identify this transport in both directions. The division by the shift in
`adapt` cancels the factor in the covering coordinate, so the same
integral exponent labels both characters. These identities do not require
regularity of the exponent or a character formula for $Θ$.
