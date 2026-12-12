# Rational Tate comparison at an arbitrary algebraic closure

`AbelianScheme.hasRationalTateFrobeniusRange_at_algClosure`
identifies the image of the scalar-extended rational Tate map
with the genuine Frobenius intertwiners when the test scheme is
the spectrum of any algebraic closure of the finite field.
`AbelianScheme.extendRationalTateHomMapAt_injective_at_algClosure`
proves injectivity at each invertible prime.

An isomorphism of test schemes induces a linear equivalence
`Tate.PrimeAdic.rationalTestIso` by restriction. These equivalences
commute with rational homomorphisms and conjugate the maps on
linear Hom spaces. An equivalence of algebraic closures over
the finite field transports the rational comparison and the
Frobenius-intertwining condition to the chosen test scheme.

This is the change of geometric point in the rational Tate
comparison used in Kottwitz, *Points on some Shimura varieties
over finite fields*, §10, Lemma 10.7, p. 406.
[Kottwitz](https://doi.org/10.2307/2152772)
