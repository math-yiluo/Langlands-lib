# Models over the localizations of a number field

Let `K` be a number field. For a set `S` of finite places of `K` and a finite
place `v ∉ S`, the `S`-integers `S.integer K` lie in the localization
`v.valuationSubringAtPrime K` of the ring of integers at `v`
(`mem_valuationSubringAtPrime_of_mem_integer`, from the description of the
valuation subring by `v`-adic valuation at most one).
`integerToValuationSubringAtPrime S v hv` is this inclusion, and
`algebraMap_comp_integerToValuationSubringAtPrime` records that it is
compatible with the inclusions of both rings into `K`.

## Main result

`exists_valuationSubringAtPrime_models` takes as hypothesis the proposition
`NumberFieldAbelianModelStatement` (smooth proper models over rings of
`S`-integers carrying an abelian scheme, stated in the module
`Langlands.AbelianScheme.NumberFieldAbelianModelStatement`); this module does
not prove that proposition. Under
this hypothesis, for a smooth proper scheme `X` over `Spec K` and an abelian
scheme `A` over `X`, there is a finite set `S` of finite places such that for
every finite place `v ∉ S` there are

* a smooth proper morphism `f : 𝒳 ⟶ Spec O_(v)`, where
  `O_(v) = v.valuationSubringAtPrime K`,
* a morphism `j : X ⟶ 𝒳` such that the square formed by `j`, the structure map
  of `X`, `f` and `Spec K ⟶ Spec O_(v)` is a pullback square, and
* an abelian scheme `B` over `𝒳` whose base change along `j` is isomorphic to
  `A`.

## Proof

The hypothesis gives `S`, a smooth proper model `M` over `Spec O_{K,S}`, an
isomorphism `e` over `Spec K` from its generic fibre to `X`, and an abelian
scheme `B₀` over `M` whose base change to `X` is `A`. For `v ∉ S`, `𝒳` is the
base change of `M` along `g : Spec O_(v) ⟶ Spec O_{K,S}`, which is smooth and
proper by base change. Since `Spec K ⟶ Spec O_(v) ⟶ Spec O_{K,S}` is the
generic point of `Spec O_{K,S}`, the morphism `j` is induced by the universal
property of the pullback, and the pasting lemma for pullback squares
(`IsPullback.of_right`) shows that `X` is the generic fibre of `𝒳`. The
abelian scheme on `𝒳` is the base change of `B₀`, and its base change along
`j` is identified with `A` through the Library's `baseChangeCompIso` for
composite base changes and the isomorphism given by the hypothesis. The
generic-fibre isomorphism `e` is used through its image `e₁` under the
forgetful functor from schemes over `Spec K`, which keeps the terms in
pullback form.

## Origin

This is the routine passage from a model over the `S`-integers to models over
the local rings at the places outside `S`, by base change.
