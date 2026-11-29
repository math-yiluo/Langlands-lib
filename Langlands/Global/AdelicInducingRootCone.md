# The inducing root cone from tests on relative split rays

`InducingRootConeStatement` concerns a normalized parameter of an
inner standard parabolic. Assume its restriction to the outer split
component is zero. For each simple root selected by the outer index
and absent from the inner index, take an inner positive point whose
root logarithms vanish at the other such roots and are positive at
that root. If the parameter has norm at most one on these points,
its real restriction to the inner split component is a nonpositive
linear combination of the restrictions of the outer simple roots.

`inducingRootCone` divides the parameter pairing on each axis by
that axis's root logarithm to obtain the coefficients. For an
arbitrary real functional on the inner character lattice, subtract
its components along the axes. The resulting functional vanishes
on all outer selected roots. Realize it as the logarithm of a
positive point. The root annihilator description identifies its
ambient image with a point of the outer split component, where the
parameter vanishes. This proves the linear combination by
nondegeneracy of the pairing. The coefficients are nonpositive by
the norm tests.

These are the relative directions in the real exponent expression
used by Lapid, *On Arthur's asymptotic inner product formula of
truncated Eisenstein series*, (13) and Lemma 6, printed p. 322.
