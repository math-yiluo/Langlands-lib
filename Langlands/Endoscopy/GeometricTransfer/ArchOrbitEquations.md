# Conjugation into an algebraic matrix subgroup

This module applies `ArchOrbitCover` to the finite conjugacy support
condition of Mœglin–Waldspurger, vol. 1, I.5.2, p. 121. It reduces
finiteness inside one ambient matrix conjugacy class to a local condition.

Let $F$ be `RCLike` and let $H$ be a subgroup of $\mathrm{GL}_n(F)$
given by polynomial equations in the entries of a matrix and its
inverse. For any invertible matrix $s$, `PreconnectedCover.conjugators`
covers
$$
  \{g\in\mathrm{GL}_n(F) \mid gsg^{-1}\in H\}
$$
by finitely many preconnected subsets. There is no requirement that
$s$ lie in $H$.

First `rcLike` replaces each coordinate by $x+yI$ with two real
variables. Induction on a polynomial writes both its real and its
imaginary parts as real polynomials. This coordinate map is a continuous
surjection even when $I=0$, so the real cover maps onto the desired
locus. Next `generalLinear` adjoins both matrix inverse equations to
the polynomial conditions. Evaluation of the two generic matrices
on this locus gives a continuous map into the units with the required
image. Substitution of $X s Y$ and $X s^{-1} Y$ for the two matrices
in the equations of $H$, with $Y=X^{-1}$, gives the cover above.

`finite_conjugacy` assumes that for each $a\in H$, every $u$ sufficiently
close to the identity for which $uau^{-1}\in H$ gives an element
$H$-conjugate to $a$. For $k$ close to $g$ in the displayed locus,
apply this assumption to $a=gsg^{-1}$ and $u=kg^{-1}$. Thus the
relation on the locus of having $H$-conjugate images satisfies the
local hypothesis of `PreconnectedCover.representatives`. Its finite
list maps to a finite list in $H$ representing every $H$-class in
the ambient class of $s$.
