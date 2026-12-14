# Spherical transfer commutes with inversion

`linearCompactLevel` packages the product of the integral linear levels above a rational prime. At a prime unramified in the CM field, `transfer_inversion` proves that every `UnitarySphericalBaseChange` for the given unramified chart commutes with inversion of rational spherical functions. Consequently `transferCharacter_inv` sends inversion to complex conjugation for the pullback of a star-preserving unitary corner character, for any Haar measure.

## Origin and proof

This is a consequence of the exponent identity `unitaryBaseChange_mapDomain` and Satake injectivity. On each linear factor the transpose of the inverse belongs to the double coset of the inverse. The reversal matrices also belong to the level, so `linearDual` evaluates spherical tests as inversion does. The corresponding unitary identity is `unitaryDual_hecke`.

On both sides `mapDomain_dual` therefore changes the sum over Iwasawa exponents by negative reversal. The norm on exponents commutes with negative reversal, so the two proposed transfers have equal exponent sums. To recover the functions, first use injectivity of `unitaryExponentHom` to recover the sums on cocharacters, then apply the injectivity of the unitary Cartan datum's Satake map. Finally `rationalCharacter_inv` gives the character formula.
