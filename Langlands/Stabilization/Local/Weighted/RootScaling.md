# Rational scaling of roots

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.8, printed pp. 203–206, work with the absolute roots of an
untwisted group and a positive definite invariant form. Here $R$ is the
finite set of roots in the real character space with the dual form.
The inner product identifies the real cocharacter space with this space.

`IsRootFunctionB R B act` imposes the conditions on p. 204. The values of
$B$ on $R$ are strictly positive rationals. They are invariant under sign,
root reflections and the quasi-split Galois action `act`. The reflections
through the root hyperplanes generate the Weyl group. On each irreducible
component either $B$ is constant or $B(\alpha)/(\alpha,\alpha)$ is
constant. `SameComponent` uses chains of roots with consecutive inner
products nonzero, so distinct components are orthogonal. `AdmissibleB`
collects the conditions independent of the Galois action.

`scaledRoot` and `scaledCoroot` are the paired vectors

$$
j(\alpha)=B(\alpha)^{-1}\alpha,
\qquad
B(\alpha)\check\alpha
=B(\alpha)\frac{2}{(\alpha,\alpha)}\alpha.
$$

`scaledRoots` forms $\Sigma(T,B)$ and `restrictedB` forms its distinct
nonzero restrictions to $a$, by orthogonal projection. Take $a$ to be
the space of the connected centre of a Levi over the splitting field
or the space of its split component over the ground field.

`selectedRoots R B D` selects the **original** roots $\alpha$ for which
$j(\alpha)$ lies in the $\mathbb Z$-submodule $D$ of II.1.8(3), p. 205.
For II.1.8(5), p. 206, `multipleRootsB R B a β` selects the original
roots with $j(\alpha)|_a\in\mathbb Z\beta$. This includes the Levi
roots with zero restriction. The associated group $G_\beta$ need not
embed into $G$, as the example with $\mathrm{SO}(5)$ on p. 206 shows.
These definitions describe root sets only.
