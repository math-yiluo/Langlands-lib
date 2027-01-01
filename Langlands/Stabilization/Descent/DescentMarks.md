# Marked points of the simple root groups

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.5.2, p. 814, choose a pinning of the connected centralizer
and require the modified Galois action to preserve it. This module gives
the geometric points attached to an arbitrary split pinning for the
normalization in `DescentSimpleStatement`.

For each simple root $i$ take the additive root homomorphism whose
differential sends the standard tangent vector to the vector of the
pinning. `mark P i` evaluates this homomorphism at one. `rootGroup P i`
is the group of field points of the intrinsic root subgroup.

`DescentMarksStatement` asserts that over an algebraically closed field
the stabilizer of the mark under torus conjugation is the kernel of $i$,
distinct simple roots give disjoint orbits, and the orbit is the whole
root group with its identity removed. These are consequences of torus
equivariance of the root homomorphisms and independent prescription of
simple root values on the split torus. In particular, to verify the orbit
condition in `DescentPinned.Orbits` it suffices to transport the simple
root groups by a common permutation and preserve nonidentity.
