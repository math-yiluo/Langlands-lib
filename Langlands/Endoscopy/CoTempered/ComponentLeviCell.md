# Source Levi quotient of a stable orbit

This internal calculation in the setting of AGIKMS Appendix B, especially
Proposition B.3.2(2a), expresses `StableCell.refined` in terms of the
original Levi representation.

Let $p:Q\to L$ be a homomorphism from the inducing subgroup and suppose
$e$ identifies $\sigma$ with $(\chi\rho)\circ p$ for a character $\chi$
and a representation $\rho$ of $L$. The map `radicalMap` applies
$x\mapsto p(w^{-1}xw)$ on the intersection of the orbit stabilizer and the
target radical. Suppose its image equals a subgroup $U\le L$ and $\chi$
is trivial on $U$. Then `sourceEquiv` identifies the inducing quotient
with the trivial localization of $\rho$ at $U$, sending $[v]$ to $[e(v)]$.
The proof restricts $e$ to the intersection, drops the trivial twist,
descends it and its inverse to coinvariants, then uses
`Jacquet.coinvariantsOfRangeEquiv` and equality of the relation submodules.

For $x$ in the refined parabolic, `sourcePoint` conjugates its target
Levi projection by $w^{-1}$ into $Q$. Write $z(x)$ for the result and
$r(x)$ for the relative Haar factor `ratio` on the projection. By
`sourceEquiv_action` the refined action on the new space sends
$$
 [v]\longmapsto r(x)\chi(p(z(x)))[\rho(p(z(x)))v].
$$
Indeed, the section action before transport is $\sigma(z(x))$ multiplied
by $r(x)$, and $e$ intertwines $\sigma$ with the twisted pullback.

`presented_of_source` uses this formula to identify the representation of
the refined subgroup with any proposed coefficient on this Jacquet space
having the indicated action on classes. For the outside operator $T$, the
remaining class test is $[e(B\sigma(y)v)]=T[e(v)]$. These two calculations
allow `presented_of_coefficient` to change a presentation of the piece on
the source Levi quotient to one on the actual refined coefficient.
