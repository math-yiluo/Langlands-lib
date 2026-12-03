# Orthogonality of the toric and fixed parts under a polarization

`strictHenselianToricWeilOrthogonality` proves
`StrictHenselianToricWeilOrthogonalityStatement` at every universe. The rational
`ℓ`-adic Weil pairing along the Mumford homomorphism of an ample line bundle
vanishes between the toric part and the fixed part. This is the inclusion in
SGA 7 I, Exposé IX, Théorème 2.4, (2.4.6), in the polarized form of (2.5.2).

The proof applies `strictHenselianToricWeilOrthogonality_of_finite` to
`strictHenselianFiniteToricWeilOrthogonality`. The finite-level theorem gives
vanishing for torsion sections whose first argument reduces into the torus and
whose second argument reduces into the identity component. Its specialization
argument identifies the finite Weil value with a comparison scalar of two
multiplication pullbacks of the Poincaré line bundle.

The reduction identifies the rational fixed part with the rational Tate
module of the integral Néron points and lifts integral torus Tate vectors
using specialization. By bilinearity it reduces to pure tensors and scales
the second integral Tate vector by a positive exponent of the component group.
The scaled torsion sections reduce into the identity component at every level,
so the scaled integral pairing vanishes coordinatewise. The exponent is
invertible over `ℚ_ℓ`, which gives the required vanishing on rational vectors.
