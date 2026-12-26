# Rational transport with a split torus centralizer

This is a descent argument for the unit-discriminant case of Halleck-Dubé,
Lemma 16.17(1), pp. 155–156. It separates a field-of-definition issue from
integrality. A single finite unramified splitting field with a diagonalizer
for one representative works for the whole geometric class.

## Rational descent

`RationalLie.SplitCentralizer x` requires a split torus representing the
full scheme centralizer of $x$. Suppose $G$ is affine and locally of finite
type over a field $F$. If $g$ carries $x$ to $y$ over a Galois extension
$K/F$, then $g^{-1}\sigma(g)$ fixes $x$. The representing monomorphism
$i:T\to G$ lifts these elements uniquely to a cocycle $c$ in $T(K)$.
The coordinates of $g$ are defined over a finite subextension, so $c$ is
trivial on its fixing subgroup. Hilbert 90 for the split torus gives
$c(\sigma)=t^{-1}\sigma(t)$. Thus $g i(t)^{-1}$ is fixed and still carries
$x$ to $y$. `RationalLie.SplitCentralizer.descend` descends this point and
checks the action after extension of scalars.

## The same stage and toral coordinates

In `LocalLevi.FiniteDiagonalization.of_geometric`, let $m$ send $x$ to
$z$ over the finite stage and $a$ send $x$ to $y$ geometrically. Toral
regularity identifies the centralizer of $z$ with the pinned torus, which
splits at this stage. The base change comparison for the adjoint action
identifies $a m^{-1}$ with a geometric transporter from $z$ to $y$ over
the stage. Apply rational descent there and invert the resulting point.
The inverse carries $y$ to $z$, giving precisely the original coordinates.
No integral condition on $y$ enters this argument.
