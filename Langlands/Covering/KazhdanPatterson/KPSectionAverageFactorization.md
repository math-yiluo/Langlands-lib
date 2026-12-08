# Spherical factorization of averaged Eisenstein sections

Kazhdan and Patterson, *Metaplectic forms* (1984), §II.1, p. 109, express
the averaged section as a product of local spherical vectors outside a
finite set of places. `exists_kpSectionAverageFactorization` obtains this
formula under the hypothesis that at each nonexceptional place the integral
torus lifts detect every torus element outside the local inducing subgroup
by a nontrivial commutator.

The average has the torus and unipotent laws of induction. On the central
coefficients its inducing character equals the original genuine character
and the half modulus is one. Commutation with right translation transfers
both the given local level invariance and invariance under the product of
lifted levels away from a finite set. `kpLocalSphericalVectorFamily` applies
the local spherical vector construction to the restriction of the adelic
inducing character at each place. The unramified character hypothesis
ensures that this vector has the normalized spherical laws at each
nonexceptional place, where it supplies the factor in the adelic product.
