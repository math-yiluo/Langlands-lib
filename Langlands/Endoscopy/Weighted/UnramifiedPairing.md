# Reduction of the unramified pairing to torus reciprocity

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, I.6.3,
p. 164, uses triviality of the pairing between integral unramified
geometric classes and unramified Weil classes. The following argument
derives that calculation from a restriction of duality to the torus in
degree one and a Lang equation on integral points.

`pointMap` includes the complex $[1\to V]$ in $C=[U\to V]$. On the
Weil side `parameterMap` projects $D=[U'\to V']$ to $[U'\to 1]$.
`PointReciprocity` requires these maps to be adjoint for the given
pairings. It also requires the ordinary torus formula for a fixed point
$b$ and an unramified Weil cocycle $t$. The value is the evaluation of
$\operatorname{val}(b)$ on $t(\mathrm{Fr})$, with the choice of Frobenius
and evaluation made together. The lattice has multiplicative notation,
so the valuation of an integral unit is $1$. These two duality laws are
inputs. `PointReciprocity.point` applies them to the pair $(1,b)$.

For a cycle $(z,v)$ with $z(\sigma)=u^{-1}\sigma(u)$, the cycle equation
shows that $b=v/d(u)$ is fixed. Multiplying $(1,b)$ by the boundary of
$u$ recovers the original cycle. If $d(u)$ has trivial valuation,
`PointReciprocity.reduce` therefore computes the pairing by evaluating
$\operatorname{val}(v)$ on the Frobenius value of the Weil cochain.

`PointReciprocity.unramified` obtains $u$ from an equivariantly embedded
group of integral points. Injectivity lifts the cocycle and inertia
identities, then [the Lang argument](UnramifiedCocycle.md) supplies a
primitive. `PointReciprocity.integral` constructs the locally constant
lift from membership in the integral image and obtains pairing value
$1$ when $\operatorname{val}(v)=1$.

Finally `mwAbsolute_integral` applies this to the two representatives of
the [absolute product](AbsoluteTorusFactor.md) and uses the explicit root
calculation. This proves value $1$ at an adapted pair given the integral
and inertia conditions, the comparison with completed points, Lang
surjectivity, the stated valuation parity conditions and extended
character values $1$. It does not claim that every matching pair has
these properties.
