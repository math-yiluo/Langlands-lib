# The unramified reference pinning

`MatchedPinning.UnramifiedData` specifies coordinates for testing a
reference torus in the unramified normalization of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue* I.6.3, p. 164. Here we
apply the integral cochain argument to the quotient of the group and
Lie factors. The assertion `relative_one` concerns this torus.

The torus splits over the inertia fixed field. We use the transfer roots
with signed denominators, with residue characteristic odd and prime to
the period. This gives unit parameters on both sides and characters
trivial on units. The ambient word evaluates on the signed parameters
and on their halves for the multipliable roots. The coroot condition on
units applies also to the factor of two, by the residue characteristic
bound. This proves `ambient_r`.

For `integral` take the quotient of the two pinning transporters and
expand the relative coordinate at arithmetic Frobenius. Every term is
in the ambient integral subgroup, using its Galois stability and the
given conditions on the transporters, the ambient Springer representative
and the Lie factors. The closed model comparison pulls this back to the
torus. An adjoint subgroup stable under the twist supplies the valuation
test on the differential and the distinguished point.

Inertia acts trivially on the root places. We assume the ambient Springer
representative depends only on the inversion set and the Lie product only
on the place permutation. Thus both products on inertia have their identity
values, and the Lie cocycle equation evaluates the second value at one.
The two coordinates defining the dual cochain are individually constant
on inertia. Injectivity and the cocycle equation give its triviality there.
These calculations supply `test`, to which `MatchedPinning.relative_one`
applies.
