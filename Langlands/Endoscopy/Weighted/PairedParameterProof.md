# Comparing absolute and tame parameter maps

`pairedParameter` proves `PairedParameterStatement`. Its first conjunct is
`mapsRegularParameters_unique`. The second combines
`MapsRegularParameters.tame_val` with `regularOrbit` from
`RegularOrbitProof` and `orbitLabel_iff` from `PairedOrbitProof`. The
equivalence of all orbits that is restricted below is the one given by
`mapsToralOrbits_unique` in `PairedOrbitProof`.

First work over an arbitrary field of values. The character comparison
commutes with precomposition by the inverse pinned operators. It also
commutes with postcomposition by an additive change of values. Thus the
test that every representative returns to the same orbit is equivalent
on both sides, using surjectivity on representatives and injectivity on
the orbit space.

Apply this to the separable closure, with the absolute Galois action
on values. Together with `MapsToralOrbits.regular_iff` this permits
restriction of the orbit equivalence by `Equiv.subtypeEquiv`. Testing
on a representative of each parameter proves uniqueness. No choice of
grading enters this part.

Next `IdentifiesParameters.symm_val` computes the geometric image of
the inverse identification. In `MapsRegularParameters.tame_val` choose
a representative of the first tame orbit. Its inclusion represents
the first absolute parameter. Transport commutes with the inclusion
on values, so the second tame orbit and the transport of the first
have the same geometric image. Injectivity of `geometricOrbit` proves
the desired equality.

Finally `regularOrbit` compares the point and label fixedness tests
operator by operator. The equality of tame orbits just proved allows
the two depth-zero tests from `IdentifiesParameters.integral_iff` to be
compared by the filtration equivalence. Rewriting by the same equality
reduces the statement on labels to `orbitLabel_iff`.
