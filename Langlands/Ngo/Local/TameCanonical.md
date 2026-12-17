# Canonical quotient of the equivariant torus points

Let $L/K((t))$ be finite. Let $I$ act on $L$ by automorphisms over the
base through $\theta$, and let $X,Y$ be dual integral lattices with an
$I$-invariant perfect pairing. The character action on $X$ must factor
through $\theta$. The group `inertiaTorus` consists of the characters
$p:X\to L^\times$ satisfying $p(ix)=\theta(i)p(x)$ for every $i\in I$.

`TameCanonicalStatement` assumes there is a choice of tame Laurent
coordinates with a primitive rotation lifted to $I$. It gives a unique
surjective homomorphism from `inertiaTorus` to $Y_I$ characterized by the
following conditions for **every** such choice.

* A point maps to the class of $y$ exactly when the order and leading
  coefficient test `tameRepresents` holds for $y$ under the perfect pairing.
* A point maps to zero exactly when it extends to a character in integral
  units with reduction in the identity component of the inertia-fixed torus.

In particular the formula is independent of the parameter, the primitive
root of unity and the chosen lift of a rotation, within the given splitting
field. This internal form of the tame calculation in Ngô §3.9 combines
`TameQuotientStatement`, `TameNeutralReductionStatement` and
`TameTransportStatement`. Applying it to a cameral cover also requires
identifying the equivariant torus and its integral subgroup for that cover.
