# Spreading out to prime-local rings of integers

Let `K` be a number field and `S` a finite set of finite places of `K`. This module passes
from the rings of `S`-integers of `K`, over which the Library's spreading-out theorems are
stated, to the rings `𝒪_K ⊗ ℤ_(p) = PrimeLocalRingOfIntegers K p` (the localization of
`𝒪_K` away from the complement of `(p)`), over which the integral Harris moduli schemes
live. The results are spreading out of smoothness and of properness: a morphism of
finite-type `S`-integral schemes with smooth (resp. proper) generic fibre becomes smooth
(resp. proper) over `𝒪_K ⊗ ℤ_(p)` for all rational primes `p` outside a finite set
(EGA IV 8.10.5 and 17.7.8 in the form of the Library's statements below).

## Rational primes below a set of places

`primesBelow K T` is the finite set of prime factors of the absolute norms `N(𝔭_v)` of the
prime ideals of the places `v ∈ T`, that is, the rational primes below the places of `T`.
It is monotone in `T` (`primesBelow_mono`).

`mem_primesBelow_of_natCast_mem` proves that if `p` is a prime number with `p ∈ 𝔭_v` for
some `v ∈ T`, then `p ∈ primesBelow K T`. Proof: `N(𝔭_v)` is nonzero and lies in `𝔭_v`
(`Ideal.absNorm_mem`). If `p` did not divide `N(𝔭_v)`, the two integers would be coprime,
so `1 = a p + b N(𝔭_v)` in `𝒪_K` would lie in `𝔭_v`, which is impossible.

## The inclusion of `T`-integers into `𝒪_K ⊗ ℤ_(p)`

`mem_range_primeLocalRingOfIntegersToField` proves that an element `x` of `K` with
`v(x) ≤ 1` for every place `v` with `p ∈ 𝔭_v` lies in the image of the injective map
`primeLocalRingOfIntegersToField K p : 𝒪_K ⊗ ℤ_(p) → K`. Proof: write `x b = a` with
`a, b ∈ 𝒪_K`, `b ≠ 0`. The norm `d = N(b 𝒪_K)` is a nonzero element of `b 𝒪_K`, so `d x`
lies in `𝒪_K`. Write `d = p^e d'` with `p ∤ d'`. At places not above `p` the integer `p`
is a unit, so `v(d' x) = v(d x) ≤ 1`; at places above `p`, `v(d' x) ≤ v(x) ≤ 1` by
hypothesis. Hence `d' x ∈ 𝒪_K` (`HeightOneSpectrum.mem_integers_of_valuation_le_one`), and
`x` is the image of the fraction `(d' x) / d'`, whose denominator is prime to `p`.

For `p ∉ primesBelow K T`, every place above `p` lies outside `T`, so each `T`-integer
satisfies this hypothesis. `integerToPrimeLocal K T p hp` is the resulting ring
homomorphism from the `T`-integers to `𝒪_K ⊗ ℤ_(p)`, characterized by
`primeLocalRingOfIntegersToField_integerToPrimeLocal`: composed with the map to `K` it is
the inclusion. `integerToPrimeLocal_comp` proves compatibility with the Library's
inclusions `numberFieldSIntegersMap K hST` of `S`-integers into `T`-integers for `S ⊆ T`;
both sides agree after the injective map to `K`.

## Spreading out

`overPullbackMap_comp` proves that for a morphism property `P` stable under base change, a
morphism `f` of schemes over `S₀` whose base change along `b : S' ⟶ S₀` has `P` also has
`P` after base change along `a ≫ b`, for any `a : S'' ⟶ S'`. It combines Mathlib's
`MorphismProperty.overPullbackMap` with the natural isomorphism
`Over.pullbackComp a b : Over.pullback (a ≫ b) ≅ Over.pullback b ⋙ Over.pullback a`.

`exists_primesBelow_smooth` proves the following. Let `X` and `Y` be locally of finite type
and quasi-compact over `Spec` of the `S`-integers of `K` and `f : X ⟶ Y` a morphism over
it whose base change to `Spec K` is smooth. Then there are a finite set `N` of rational
primes with `primesBelow K S ⊆ N` and, for every prime `p ∉ N`, smoothness of the base
change of `f` along `Spec 𝒪_K ⊗ ℤ_(p) ⟶ Spec` (`S`-integers) given by
`integerToPrimeLocal K S p`. Proof: `numberFieldSpreadEventualSmoothness`, the Library's
proof of `NumberFieldSpreadEventualPropertyStatement @Smooth`, gives a finite set
`T ⊇ S` of places such that the base change of `f` to the `T`-integers is smooth. Take
`N = primesBelow K T`. For `p ∉ N` the map `integerToPrimeLocal K S p` factors as
`numberFieldSIntegersMap` followed by `integerToPrimeLocal K T p`
(`integerToPrimeLocal_comp`), so `Spec` of it factors through `Spec` of the `T`-integers,
and `overPullbackMap_comp` applies.

`exists_primesBelow_isProper` is the same statement for properness, deduced in the same
way from `numberFieldSpreadEventualProperness`, the Library's proof of
`NumberFieldSpreadEventualPropernessStatement`.

The schemes and the number field are in universe `0`, the universe of the integral Harris
moduli schemes.
