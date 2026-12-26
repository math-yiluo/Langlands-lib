# Extension of the dual twist over the Weil group

`dualTwist_spec` proves `DualTwistStatement`. The constructions are those
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.4, pp. 7–8.

The split pinning of the dual based datum gives connected reductivity.
The dual pinned lift acts on the inverse of the based automorphism, so
inversion reverses the order of composition. The results of `PinnedTwistProof`
give the identity, independence of origin, finite order and commutation with
the star action. The square for the pinned action on the torus gives the
specified formula for evaluating a section on a character.

On points this commutation allows `SemidirectProduct.congr` to act on the
dual factor and fix the Weil factor. These two restrictions determine the
extension, since every element is the product of its two coordinates. The
right action on the twisted dual follows by applying the extension on the
first factor.

For a change of pinning by $y$, the new origin for an automorphism $A$
has coordinate $y A(y)^{-1}$. Its adjoint action on $z$ is
$y A(y^{-1} z y)y^{-1}$, so it fixes the new Weil section pointwise and
acts by the conjugated twist on the dual group. Finally the semidirect
product relation shows that the coordinate of $(g,w)$ relative to the new
section is $g\,{}^w y\,y^{-1}$ in the dual group.
