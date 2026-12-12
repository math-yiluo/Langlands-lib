# A single element detects rational Tate invariants

`HasCommonFixedVectors` means that one element has the same fixed vectors
on the rational Tate module as the entire acting group. An element whose
image generates the action on every prime-power torsion group satisfies
this condition.

The proof uses the integral Tate module as the inverse limit of the actual
torsion groups. After multiplying a rational vector by a power of the
prime, the vector comes from the integral Tate module. Equivariance and
injectivity of the integral-to-rational map show that this integral vector
is fixed by the generator. Each finite coordinate is then fixed by every
element of the image, since each is an integer power of the generator's
image. The equality on integral vectors follows coordinatewise, and
cancelling the prime power gives equality on rational vectors.

For absolute inertia over a nonarchimedean local field, suppose the residue
characteristic is prime to the Tate prime and the inertia action has
prime-power image at each level. The inclusions of the smaller torsion
groups into the larger ones are injective and equivariant, so an inertia
element acting trivially on a larger level acts trivially on the smaller
one. Continuity of the geometric finite-level action gives continuity of
its composite with the inertia homomorphism. The simultaneous generation
theorem in `CoprimeInertiaGenerator` then provides the required element.
