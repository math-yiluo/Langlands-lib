# Closed supports over finitely many derived cosets

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), V.2.1, p. 497, proof of (6), use finiteness of the image of the
support of a geometric distribution in the real derived quotient. The
Library's `realGeom` expresses support on a finite union of twisted orbits
by testing away from that union. Such a union need not be closed.
`GeometricCosetsStatement` gives a closed supporting set suitable for the
uniform order bound in the character recovery argument.

Let \(d:H\to G\) represent the derived subgroup of a connected reductive
real group. Use an affine chart with geometrically inner twist \(\alpha\)
and the action \(x\mapsto g^{-1}x\alpha(g)\). The reduction takes the
Trace Formula result `RealAdjointFiberStatement` for every twist of \(H\)
and every real characteristic polynomial as an explicit premise.
It asserts that the closure of each twisted orbit in \(G(\mathbb R)\) is
contained in a finite union of real twisted orbits. The key point is that
on the coset \(d(H(\mathbb R))x\) one can use the twist induced on \(H\)
by \(\operatorname{Int}(x)\alpha\). Its adjoint characteristic polynomial
is constant along the orbit in these coordinates and has closed fibres.
This uses semisimplicity only on the derived group.

With the orbital theorem `Transfer.Archimedean.OrbitalStatement` and the
source measures of `realArchOrbital`, the second conclusion gives each
geometric form a closed supporting set \(S\) contained in finitely many
twisted orbits and covered by finitely many pairwise distinct left
derived cosets. The finite set of orbit representatives is compact.
This is a support assertion and entails no change of measure.
