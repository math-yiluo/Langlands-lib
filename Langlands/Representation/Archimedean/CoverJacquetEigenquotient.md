# Irreducible eigenquotients of covered minimal Jacquet modules

`CoverJacquetEigenquotient` packages a surjection from the compact-finite
smooth vectors to an irreducible finite-dimensional unitary representation
of the lifted compact Levi. The map intertwines the compact Levi action,
annihilates the complex nilradical action, and sends the split Lie algebra
action to multiplication by a real-linear complex character.

The proof implements the finite-dimensional Jacquet quotient step of the
subrepresentation argument in Wallach, *Real Reductive Groups I*, §3.8.
For a minimal parabolic pair of an inner-type group, the covered Jacquet
module is nonzero and finite-dimensional. Take a maximal proper subspace
invariant under both the compact Levi and split actions. Schur's lemma
makes the split operators scalar on the quotient. A linear functional
taking the value one on a fixed quotient vector recovers those scalars
as a linear function of the split Lie algebra variable. The scalar action
implies that any compact Levi invariant subspace of the quotient is also
split invariant, so maximality gives irreducibility for the compact Levi.
The quotient has continuous matrix coefficients by restriction of the
compact-finite orbit coefficients. Averaging over the compact Levi gives
the unitary realization.
