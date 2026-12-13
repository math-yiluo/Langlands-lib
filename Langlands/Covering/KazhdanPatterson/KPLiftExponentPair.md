# The two-term covering segment

`LiftExponent.exists_pair` implements the two-term construction used in
Zou, *Local metaplectic correspondence and applications* (2023), proof of
Proposition 3.14 (3) and Lemma 3.15, p. 17 of 33. It starts with an
irreducible quasicuspidal genuine representation $\rho$ of rank $d$ and
its reducibility exponent $x$.

For the segment starting at zero with length two and step $x$, take the
Steinberg block comparison and use `exists_kpSegmentInducingTensor` to get
an ascending tensor with some compatible central character. The two
constituent assertions of `kpSegmentSocleHead` give a head and a socle for
that character. The head is irreducible, has the chosen character and is
essentially square-integrable modulo the center by
`kpSegmentEssentialSquareIntegrability`.

Apply the full segment cut in `kpSegmentJacquet` to the head and socle.
For the head the factors are in descending order. The first exponent is
$x$ and the second is zero. Replace the zero twist by the base using
`kpRealPowerTwistZeroIso` and invariance of the tensor condition under
block isomorphisms. The uniform two-block shape equals the pair shape
$(d,d)$, and the factor families agree at both indices. Transporting
`JacquetTensor` along these equalities yields the desired ordered factors
$\rho\nu^x,\rho$ for a block comparison at rank $2d$.
