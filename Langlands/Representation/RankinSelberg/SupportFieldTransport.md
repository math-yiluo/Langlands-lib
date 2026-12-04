# Supercuspidal supports across an isomorphism of p-adic fields

Let `K` and `J` be p-adic fields with the same prime and
`α : K ≃ J` an isomorphism of `ℚ_p`-algebras. Representations of `GL(J)` pull
back along `α` to representations of `GL(K)`. This module compares
supercuspidal supports and contragredients on the two sides.

## Components of products over `J`

`exists_irreducibleComponent_of_fieldEquiv_support` takes a smooth
representation `ρ` of `GL_{t+1}(K)` with supercuspidal support `s`, a multiset
of rank-tagged supercuspidal classes. It also takes a representation `π` of
`GL_{t+1}(J)` whose pullback along `α` is equivalent to `ρ`. It gives an
enumeration `a` of `s` and supercuspidal representations `A_i` of `GL(J)`
whose pullbacks along `α` have the classes `a i`. It also shows that `π` is
an irreducible component of the normalized product `A₁ × ⋯ × A_k` over `J`.

Proof. The support predicate `IsSupercuspidalSupport` provides an
enumeration of supercuspidal support data over `K`, realized by
supercuspidal representations `Aρ i`, together with irreducibility of `ρ`
and a subquotient presentation of `ρ` in the normalized product of the
`Aρ i`. `IsobaricData.supportDatumEquiv` turns the support data into
rank-tagged classes. The `A_i` are the pullbacks of the `Aρ i` along
`α⁻¹`, and `SupercuspidalRep.fieldPullbackSymmIso` identifies their
pullbacks along `α` with `Aρ i`. Irreducibility of `π` follows from that
of `ρ` along the continuous isomorphism `GL_{t+1}(J) ≃ GL_{t+1}(K)`. The
subquotient presentation is carried to `J` by composing with this
isomorphism and by
`PadicField.canonicalNormalizedProductInducedFieldEquiv`, which identifies
the transported product with the normalized product over `J`.

## Contragredients

`isRankContragredient_iff_fieldPullback_eq_dual` takes supercuspidal
representations `A`, `B` of `GL_{r+1}(J)` and `GL_{n+1}(J)` whose pullbacks
along `α` have classes `x` and `y`. It states that `A` is equivalent to the
smooth contragredient of `B` (with `r = n`) if and only if the rank-tagged
classes satisfy `(r, x) = (n, y^∨)`. The proof uses
`SupercuspidalClass.fieldPullback_contragredient`: pullback along `α`
commutes with the contragredient of supercuspidal classes. It also uses
the injectivity of the pullback on classes
(`SupercuspidalClass.fieldPullbackEquiv`).
