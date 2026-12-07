# Ordinary orbital integrals near regular elements

`OrdinaryOrbitalRegularNeighborhoodStatement` gives integrability of the ordinary orbital
integrand of a Schwartz–Bruhat function at a regular semisimple element of `GL_n(F)`, for a
nonarchimedean local field `F` of characteristic zero. Nonvanishing of the orbital integral
at that element gives an open neighborhood of regular semisimple elements on which every
orbital integral is nonzero for compatible Haar and quotient measures.

The proof uses the openness of separability in characteristic polynomial coordinates
(`isOpen_separable_polynomialOfCoefficients`). Choose a clopen neighborhood of the
characteristic coefficients of the given element inside the separable locus and cut the
function to its inverse image. The cutoff is supported on the regular semisimple locus
and agrees with the original function on every conjugacy class meeting the inverse image.
The normalized ordinary orbital profiles give integrability for the cutoff. Changing the
centralizer Haar measure scales the compatible quotient measure by a finite scalar, so
integrability holds for the given compatible measure. The open nonvanishing result
`ordinaryOrbital_nonzeroWindow` applies to the cutoff. Intersecting its neighborhood with
the inverse image in characteristic polynomial coordinates gives the asserted neighborhood
for the original function.
