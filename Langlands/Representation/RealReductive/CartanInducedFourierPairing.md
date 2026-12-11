# The Fourier coefficient as a pairing with an induced character

`ParabolicPair.exists_fourierCoefficient_eq_mul_integral_inducedRegularCharacter`
assumes `InducedCartanCharacterStatement` for the regular character of
normalized induction from basic data. The test function times the induced
character must be integrable on the ambient zero group, and its regular
orbital integrals must vanish at higher split rank. Its invariant integral
must extend from the regular cover to a continuous function integrable
against the cover Haar measure.

The induced character formula localizes the pairing to the attaching Cartan
and gives a nonempty finite sum over normalizer representatives of the Levi
classes. Inverting the representatives expresses the terms in the Cartan
conjugation convention of the cover. The ordinary class sum comes from
Knapp (1986), §X.3, (10.27) and the discussion that follows, printed pp. 352–353.

The proof uses the signed expansion of the inducing term from
`CartanInducingWeylExpansion`. The compact expansion has a nonempty index
set and a nonzero scalar. With the unitary genuine character and its transfer
to the imaginary cover, `CartanFourierPairing` integrates the expansion
against the Weyl density and the orbital integral. It gives a nonzero scalar
for this Cartan integral. The Weyl group has positive finite cardinality.
Taking the inverse of the scalar divided by that cardinality expresses the
Fourier coefficient as a fixed nonzero multiple of the induced character
pairing, independent of the test function and extension.

Shelstad (1979), Lemma 5.3 and proof, printed pp. 40–41, compares stable
invariant integrals and stable tempered characters. The ordinary comparison
uses the imaginary signature law and the tempered density argument of
Bouaziz (1994), §3.3, equation (*) and Corollary 3.3.2(c), printed pp. 581–582.
