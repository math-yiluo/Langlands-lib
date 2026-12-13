# The elliptic character cutoff and orbital averages

`kpEllipticCharacterCutoff` extends the given character values over the regular
elliptic locus by zero. This isolates the factor paired with a test function
in `kpEllipticWindowWeyl` for the elliptic pairing of Flicker–Kazhdan §24.
The projection sends the kernel to the identity and respects conjugation.
Consequently both operations preserve the cutoff locus. On that locus,
uniqueness of local character values and the character translation and
conjugation laws give genuineness and conjugation invariance.

Suppose the central quotient conjugation average of a function equals the
conjugate of the second character at good lifts of regular elliptic elements.
Then `ellipticTorusCharacterProduct_eq_kpEllipticTorusAverage` identifies the
pullback of the quotient product with the weighted average on each lifted
elliptic torus. By `ellipticTorusCharacterProduct_mk_good_regular`, both sides
vanish away from good regular lifts. At the remaining points the regular
element belongs to an elliptic centralizer, hence is elliptic, so the assumed
orbital identity applies. This comparison works for any central quotient
measure and leaves the orbital identity as a hypothesis.
