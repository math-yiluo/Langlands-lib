# Étale neighbourhoods of finite separable subextensions of a DVR

Let `V → W` be a local homomorphism of DVRs that preserves a uniformizer
and has separable residue extension. Suppose a finite separable extension `E`
of the fraction field of `V` embeds into the fraction field `L` of `W` over
`V`. Then `exists_etale_fractionRing_factorization` gives a `V`-étale algebra
`S` with an `S`-algebra structure on `E` making `E` the localization of `S` at
the nonzero elements of `V`, and a `V`-algebra homomorphism `S → W` whose
composite with `W → L` equals the composite of `S → E` with the prescribed
embedding `E → L`.

Write `A` for the integral closure of `V` in `E`. The field embedding gives
`A → W` by integral closedness of `W`. Let `P` be the inverse image of the
maximal ideal of `W`. The finite separable extension makes `A` a finite
Dedekind `V`-algebra. The image of a uniformizer of `V` is a nonzero
element of `P`, so `P` is a nonzero prime and `A_P` is a DVR. Localization extends the map to a local map `A_P → W`.
This map reflects irreducibility of the uniformizer, which generates the
maximal ideal of `A_P`. The residue field of `A_P` embeds over the residue
field of `V` into the residue field of `W`, so it is separable. The local
unramified criterion and flatness over `V` give étaleness on a principal
open `S = A[1/s]` containing `P`.

Inverting the nonzero elements of `V` in `A` gives `E` by the integral
closure localization theorem. The denominator `s` is already invertible
in `E` and maps to a unit of `W`. The two extended maps from `S` agree in
`L` by uniqueness in the localization. The proof therefore also identifies
`E` with the generic fibre of `S` by localization at the nonzero elements
of `V`.

The argument uses Mathlib's integral-closure, unramified and étale-locus
criteria. Its uniformizer argument applies with a separable residue
extension in every characteristic.
