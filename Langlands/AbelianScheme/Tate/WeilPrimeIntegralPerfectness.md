# Integral perfectness of the prime-adic Weil pairing

At an algebraically closed point of characteristic zero, the rational
prime-adic Tate vectors of the dual which pair integrally with every
integral Tate vector of the original abelian scheme form its dual
integral Tate lattice. `primeWeilIntegralDual_eq_integralImage` proves
this under the full torsion invertibility and duality hypotheses of
`WeilIntegralPerfectness`. Integral values lie in the image of the
canonical integral-to-rational map of the roots-of-unity twist.

The proof lifts the rational dual vector to the full Tate module by
setting its away component to zero. Its pairing with a full integral
test vector has integral prime component by hypothesis and zero away
component by bilinearity. The integral splitting of the twist lifts
these two integral values to one full integral value. Applying
`weilIntegralDual_eq_range` and projecting back to the prime proves
that the original dual vector is integral. Conversely, integral
vectors pair integrally by the normalization of the rational Weil
pairing.

For the form along a rational dual-valued homomorphism,
`primeRationalWeilAlongHom0BilinearMap_integral_iff` applies this result
to the image of the second input under the actual prime Tate map of
the homomorphism.
