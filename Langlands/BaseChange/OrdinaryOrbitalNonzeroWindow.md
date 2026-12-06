# Open nonvanishing for ordinary regular orbital integrals

`OrdinaryOrbitalNonzeroWindowStatement`, proved by
`ordinaryOrbital_nonzeroWindow`, applies to a Schwartz–Bruhat function on
`GL_n(K)` supported on the regular semisimple locus of a characteristic-zero
nonarchimedean local field. If one compatible pair of centralizer and quotient
measures gives a nonzero orbital integral at a regular element, there is an
open neighborhood of that element consisting of regular semisimple elements
where the orbital integral is nonzero for every compatible choice of measures.
The ambient Haar measure may vary as well.

The lemma follows from `exists_normalizedOrdinaryProfiles` and
`orbitalIntegral_eq_zero_of_compatible`. The comparison at fixed ambient
measure gives nonvanishing for the normalized profile at the starting point.
That profile is constant on an open neighborhood in the open regular locus.
For another ambient Haar measure, `IsCompatible.smul_ambient` scales the
normalized quotient by the same nonzero Haar factor. The integral against
that quotient is rescaled by the same factor. Vanishing for any compatible
pair would therefore force the normalized profile to vanish on the
neighborhood.
