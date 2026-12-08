# Constancy of the Harris centralizer sign for rational division points

The module `Langlands.Shimura.PEL.HarrisKottwitzDivisionCentralizerSign` proves that every real
representative of the stable class of a rational Harris similitude has the same centralizer sign
when the underlying algebra is division. The datum for this corollary has
its fields and algebra in universe zero.

The minimal polynomial of the underlying algebra element over the CM centre is irreducible.
It annihilates left multiplication by the element, so the regular characteristic polynomial
divides a power of the minimal polynomial. The regular characteristic polynomial is itself
the reduced characteristic polynomial raised to the reduced degree. Unique factorization and
monicity show that the reduced polynomial is a power of the minimal polynomial. In each
Harris chart, extending its coefficients along the specified CM embedding gives the
characteristic polynomial of the real point. The mapped minimal polynomial is separable, so all
roots of that characteristic polynomial have equal multiplicity.

`centralizerSign_eq_of_isStablyConjugate_diagonalPoints` combines this multiplicity computation
with rational semisimplicity and the real sign comparison in
`Langlands.Shimura.PEL.HarrisKottwitzStableCentralizerSign`. The comparison concerns the
archimedean sign entering the real stable orbital integral.
