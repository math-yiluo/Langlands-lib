# Changing the rational base of a Lie factor

Waldspurger, *Le lemme fondamental pondéré tordu*, §5.4, p. 155,
compares Lie factors on a common orbit. The following calculation allows a
separate choice of rational origin for the ordinary character on that orbit.
It follows from `LieOrbitFactor` and the transporter convention of
`OrdinaryVariation`.

Write $x'=ux$ for a rational point in the geometric orbit of $x$.
Conjugation by $u$ identifies the stabilizers equivariantly. Indeed,
$u^{-1}\sigma(u)$ belongs to the stabilizer of $x$, which is abelian by
its identification with the coefficient group $A$. Thus it commutes
with $\sigma(a)$ for each element $a$ of that stabilizer.
`rebase` uses the inverse of this identification to keep the same
coefficient group and character, with base value $d(u)$.

For a transporter $g$ from $x'$ the proof of `class_through` uses

$$
 (gu)^{-1}\sigma(gu)
 = u^{-1}(g^{-1}\sigma(g))u\cdot u^{-1}\sigma(u).
$$

Taking classes and applying the character yields `value_through`.
The two functions on the ambient space agree by this formula on the
rational points of the orbit and vanish elsewhere (`factor_rebase`).

If $d(u)=1$ and the character is the pullback of the torsion restriction
of $\kappa^{-1}$ along a supplied cohomology isomorphism, then
`factor_at_newBase` identifies the common value at $gx'$ with
`transporterWeight` for $\kappa^{-1}$. This inversion uses the positive
transporter cocycle $g^{-1}\sigma(g)$, as in `OrdinaryVariation`.
Existence of an origin with value one and the character identification
are separate geometric inputs.
