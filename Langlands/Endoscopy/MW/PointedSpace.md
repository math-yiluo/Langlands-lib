# Rational origins in twisted spaces

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.1.1, p. 3, gives the bitorsor and the automorphism attached to each point.
With a rational origin $\delta$, left translation identifies the space with
$G$ over $F$. Write $\theta=\operatorname{ad}_\delta$. On the points of every
scheme over $F$, the two actions in these coordinates give
$g\cdot x\cdot h=g x\theta(h)$. They come from multiplication and the
scheme automorphism $\theta$. The origin $b\delta$ has automorphism
$\beta=\operatorname{Int}(b)\circ\theta$.

`PointedSpaceStatement` expresses the identification by `IsSpaceChart` for
the identity inclusion and the entire space. It asserts that $p\mapsto p b$
is natural, bijective and intertwines both actions. On rational points it
identifies the bitorsor adjoint of `rationalTwist` with the action of
`adjointAt`. The convention for `TwistedSpace.conj` uses $g^{-1}$ on the
left. Thus it is `twistedAction` with the inverse group element. The ordinary
twist gives $g^{-1}xg$.

Finite order modulo inner automorphisms over the algebraic closure and the
subgroup of fixed rational central points are independent of the origin.
`FixedCentral` tests centrality after every pullback. The actions by conjugation
of $p(b\delta)$ and $(p b)\delta$ agree as scheme automorphisms. The statement
identifies rational centralizers and conjugacy, the semisimple and strongly
regular loci of `SimultaneousTransfer.Source`, and `StableInChart` for the two
origins. Semisimplicity uses a geometric invariant Borel pair. Strong regularity
uses a smooth affine model of the full fixed group, commutative with torus
identity component, as in I.1.3, p. 5. The stable condition is (st1) of I.4.4,
pp. 81–82, on semisimple elements. The same formula is compared on all points.

I.1.5, p. 8, allows a character nontrivial on $Z(G;F)^\theta$. Independently
of the origin and for any character $\omega$, the statement gives a consequence
of this obstruction. Every complex function transforming by $\omega$ under
rational right conjugation then vanishes. No relation between the twisting
automorphism and the choice of character is imposed. These coordinate results
work over arbitrary fields. They do not construct the Langlands character.
