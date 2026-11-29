# Cartan chains in quintic root orbits of an anisotropic torus

`Langlands.GroupScheme.AnisotropicQuinticRootOrbitCartanStatement` takes
an affine commutative group scheme that is an anisotropic torus and
splits over a quintic Galois extension. It is mapped into an affine
locally finite-type group, with closed immersion after extension, and
has supplied reduced symmetric root-datum data over the splitting
field. For a generator \(\sigma\) of the Galois group and any root, the
sum of the five Galois translates of its coroot vanishes. The four
roots obtained from the first four powers of either \(\sigma\) or
\(\sigma^2\) have Cartan matrix \(A_4\). The pointwise result is
`IsRootDatumOf.exists_quinticRootOrbit_cartanA4`.

The Galois orbit sum of the coroot descends to a cocharacter over the
ground field. Anisotropy makes the descended homomorphism from the
split one-dimensional torus trivial. Base change identifies it with the
original orbit sum. The ordinary Galois action on the actual root datum
transports roots and coroots, so `quinticRootOrbit_cartanA4` gives the
Cartan chain. For a finite reduced root datum, the simple-reflection
formulas extend symmetry of the Cartan matrix on a simple base to the
full root–coroot pairing, so the symmetry hypothesis need only be
verified on a base.

This is the root-orbit type calculation used in V. Platonov and
A. Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.8, proof of
Proposition 6.25, printed p. 394. The pairing calculation gives the chain
by reading the orbit in one of its two cyclic orders.
