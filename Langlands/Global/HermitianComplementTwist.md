# Changing the line coefficient on a complementary summand

Write $p=1-e$ for the complement of a scalar idempotent. For units $a,d,b$,
`IsComplementFrameTwist σ a d b e I` assumes

$$pσ(b)db=pa,$$

and stability of the additive lattice $I$ by $p$ and by right multiplication
by $b$ and $b^{-1}$. The inverse change satisfies the same conditions with
$a,d$ exchanged. These hypotheses allow a change of coefficient on the
summand complementary to a deep congruence filtration.

`frameLineChange` is $U(x,y,z)=(bx,y,z)$. Direct expansion of the pairing
shows that on the $p$ summand this takes the form with coefficient $a$ to
the one with coefficient $d$. Thus `transport` sends an isometry $g$ for
$a$ to the map

$$x\longmapsto ex+pUgU^{-1}x.$$

The inverse is obtained by using $g^{-1}$. The two projected pairings add
to the full pairing by `framePair_smul_idempotent`, so the new map is an
isometry for $d$.

Given `IsFrameCongruenceLevel` for both coefficients, `transport_mem` proves
that the new map satisfies the weighted column tests if $g$ does. Indeed
$pdb=pσ(b^{-1})a$ and stability under the involution converts the right
multiplication bound to the required left multiplication bound. Hence $pU$
carries the weighted lattice for $a$ to that for $d$. The inverse line change
fixes the hyperbolic vectors and multiplies the first vector on the right by
$b^{-1}$. The latter factor commutes with $g$ by `frameUnitary_right` and
preserves the weighted lattice.
