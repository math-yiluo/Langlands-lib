# A coefficient in an alternating Weyl expansion

Given a Weyl-indexed character map \(\psi\), weights \(\varepsilon\), and a
character \(\chi\) of the cover, `rhoCoverWeylFibreSum` sums \(\varepsilon(w)\)
over the finite set of Weyl elements with \(\psi(w)=\chi\).

The theorem `exists_rhoCoverCoefficient_of_weylAlternatingExpansion` isolates
the finite sum in the occurrence direction of the compact Cartan character
statement. It assumes an elliptic Cartan for an inner-type group, a finite
Cartan Weyl group, and an alternating expansion with continuous seed
\(\eta\) and nonzero scalar \(c\). Each normalizer representative transports
the positive system. The module `RhoCoverWeylTranslate` identifies the Weyl
translate on functions with composition by a continuous homomorphism
of the cover. Composing \(\eta\) with that homomorphism gives a continuous
character for each term.

The identity normalizer element preserves the positive system and acts
trivially on the cover. Therefore its character term is \(\eta\). Every term
whose character equals \(\eta\) has imaginary signature \(+1\), since the
signature is a power of \(-1\) and a stabilizer with signature \(-1\) is
excluded. The coefficient at \(\eta\) is thus \(c\) times the cardinality of
this nonempty fibre.

The proof takes the image of the Weyl-indexed character map as a finite set
and rewrites the numerator as a sum over that image. It uses
`rhoCoverWeylFibreSum` with the imaginary signatures as weights and
multiplies by \(c\). Erasing \(\eta\) from the image gives the finite
remainder in `IsRhoCoverCoefficient`.
