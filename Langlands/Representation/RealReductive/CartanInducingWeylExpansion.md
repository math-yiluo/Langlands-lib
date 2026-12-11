# The Weyl expansion of the inducing term on the imaginary cover

`ParabolicPair.inducingCharacterTermOnCartan` takes a complex-valued function
on the zero Levi's zero group, a complex linear exponent on the split Lie
algebra, and a point of the attaching Cartan in the ambient zero group. It
evaluates the discriminant-weighted inducing term at the image of that
point in the full Levi \(MA\), using the identification of the split Lie
algebra with the split part of the Cartan. The inducing factor is the Levi
character times the split exponential in Knapp (1986), *Representation
Theory of Semisimple Groups*, §X.3, (10.23), printed p. 349. Its translates
occur in the normalizer sum in (10.27), printed p. 352.

The expansion theorem assumes a signed Weyl expansion on the regular
compact Levi cover. The equivalence with the compact part of the ambient
imaginary cover must preserve the base element in the ambient group and
the square-root coordinate. The complex exponent must agree with the
differential of the prescribed cover character on the split directions
in the ambient zero-group Lie algebra. Under these assumptions the
expansion extends to a lift of an ambient-regular point.

The proof decomposes the lift into a compact point and a lifted split
exponential. The imaginary root characters are trivial on the split factor,
so removing it preserves the imaginary denominator and gives a regular
compact Levi lift. Lifted normalizer elements carry the compact signature
and fix the split factor. Character multiplicativity then combines the
compact numerator with the split exponential, with the norm of the imaginary
denominator as an overall factor.

Bouaziz (1994), §3.2, printed p. 579, and §3.3, equation (*), printed p. 581,
give the imaginary-root orbital phase and its signature law on the ordinary
Cartan. The cover calculation extends that law to the compact and split lifts.
It supplies the signed numerator for the ordinary Fourier pairing, patterned
on the stable Fourier comparison in Shelstad (1979), Lemma 5.3 and proof,
printed pp. 40–41, and its ordinary counterpart in Bouaziz (1994),
Corollary 3.3.2(c), printed p. 582.
