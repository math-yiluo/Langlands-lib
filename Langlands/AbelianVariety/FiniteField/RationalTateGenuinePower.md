# Tate intertwiners of powers of genuine Frobenius

`AbelianScheme.HasGenuinePowerTateRange` says that the
intertwiners of the same power of genuine Frobenius on the
rational Tate modules of two geometric fibres lie in the
image of the scalar-extended geometric Hom space.
`linearIntertwiners_genuinePower_le_range` proves the inclusion
for every positive power and every invertible prime.

The proof takes an intermediate field whose degree is the
exponent of the power. The pulled-back genuine Frobenius
power is the genuine Frobenius of the enlarged finite field.
The rational Tate comparison over that field supplies a
preimage of the intertwiner. Pullback and conjugation by the
successive base-change isomorphisms transport this preimage
to the specified geometric fibres.

This carries out the finite-field enlargement for the Tate
comparison in Kottwitz, *Points on some Shimura varieties
over finite fields*, §10, Lemma 10.7, p. 406.
[Kottwitz](https://doi.org/10.2307/2152772)
