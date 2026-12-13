# Twisting the metaplectic character identity

`IsKPCharacterLift.realPowerTwist` proves the character calculation behind
Zou, *Local metaplectic correspondence and applications* (2023),
Proposition 3.14 (3), p. 17 of 33. It works directly with the defining
identity for `IsKPCharacterLift` and allows any real parameter $t$.

Twist the covering representation by the pullback of the determinant norm
raised to $t$ and the linear one by the determinant norm raised to $nt$.
Both characters have open kernel, so the twisted representations remain
admissible. Twisting preserves irreducibility, and the pullback is trivial
on the central kernel, preserving genuineness.

At the star lift of $x$ the pullback contributes $|\det(x^n)|^t$ because
the projection is $x^n$. For every summand indexed by $s$ with $s^n=x^n$,
`realPowerCharacter_natCast_mul_apply` gives
$|\det s|^{nt}=|\det(s^n)|^t$ by the power law for positive real numbers.
`HasCharacterValue.twist` supplies the twisted character values on both
sides. Distributing the common factor through the finite-support sum and
checking its conditional summands now gives the new identity.

The auxiliary lemma `IsKPCharacterLift.congr_right` transports the linear
representation along an equivariant equivalence, using invariance of
irreducibility, admissibility and character values. This permits any
isomorphic model of the linear twist in the resulting relation.
