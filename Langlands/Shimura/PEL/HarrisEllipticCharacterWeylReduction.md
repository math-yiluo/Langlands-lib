# Weyl-alternant reduction of the regular elliptic Harris character sum

`HarrisMultiplierOneWeylCharacterStatement` specifies the connected
character input in the Harris normalization. For an irreducible
compact-finite summand of a packet member, it asks for a continuous
regular-locus representative of the multiplier-one operator trace, with
the pullback of the supplied Haar measure. Its values at inverses of
regular diagonal points are the signed signature-subgroup alternant of
the permuted shifted highest weight, divided by the Weyl denominator.
The sign includes \((-1)^{n-1}\) and the sign of the Weyl parameter.
This is the input from Harish-Chandra's connected discrete-series
character formula used in Kottwitz's regular elliptic calculation.
[Harish-Chandra, Discrete series for semisimple Lie groups II, §41, Theorem 16](https://doi.org/10.1007/BF02392813)
[Kottwitz, proof of Lemma 3.1, p. 659](https://doi.org/10.1007/BF02100620)

`harrisEllipticCharacterWeylReduction` assumes this input and deduces the
full regular elliptic character sum. Where all multipliers are positive,
the chosen summand fills the Hilbert space and its multiplier-one
character agrees with the full character. In the single-place rank-two
case, the full character is the sum of the two opposite summand
characters. Conjugation by the negative-multiplier swap carries one
diagonal order to the other, so the single full-group value accounts for
both summand terms.

Summing the signature-subgroup quotients gives the full Weyl quotient.
Left multiplication by the Weyl parameter reindexes the full alternant
of the pullback monomial and contributes a second copy of the parameter
sign. The two signs multiply to one. The algebraic coefficient trace
gives the resulting full Weyl quotient, with a nonzero denominator
because the diagonal entries are distinct. Central normalization and
ordinary-class reindexing then give the sum over the supplied stable-class
representatives.
