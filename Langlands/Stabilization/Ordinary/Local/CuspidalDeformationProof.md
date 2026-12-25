# Proof of cuspidal deformation

## Density and constants

`dense_off_wall` varies one coordinate on which the given nonzero
character has exponent \(m\ne0\). If the original point lies on the wall,
the translated point lies there exactly when the multiplier is an
\(|m|\)-th root of unity. These form a finite set. Every neighborhood
of \(1\) in \(F^\times\) is infinite, since its image in \(F\) is a
neighborhood and the local field admits a compatible nontrivial norm.
Continuity of the variation therefore gives a point off the wall in
any open set containing the original point.

The complement of each wall is open by continuity of the character.
`dense_generic` takes the finite intersection of these dense open sets.
`genericConstant` writes a constant as a scalar multiple of the unit
in the logarithmic span and applies `LogGerm.radialUniqueness`. The
power saving gives equality to zero near \(1\) in general position.
Density supplies a point where the equality holds.

## The deformed value

For each \(p\), evaluation at \(f\) kills the range of \(C_p^*\) because
\(C_p f=0\). Its kernel therefore contains the supremum of these
ranges. At a nearby point in general position this gives
\(\rho_a(f)=0\). Detection puts the representing test \(\phi_a\) in
the local vanishing space. Membership of \(\gamma_a\) in its annihilator
gives \(D(a)=0\).

Every point of the power-saving domain is in general position, since
the radius is nonnegative. Intersecting the neighborhoods in the
expansion and the shifted hypotheses now bounds the norm of
\(-D(1)\) by the original power saving on that domain. The same bound
holds for \(D(1)\), so `genericConstant` finishes the proof.
