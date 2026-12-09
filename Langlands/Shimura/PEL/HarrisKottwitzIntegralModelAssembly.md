# Integral Harris moduli schemes at almost all primes from a model over `S`-integers

This module reduces `IntegralModelAlmostAllPrimesStatement` to three inputs. The first is
existence and finiteness of the integral representing schemes at every prime
(`IntegralRepresentabilityExistenceStatement`). The second is a model of the integral moduli
schemes over a ring of `S`-integers of `K` (`IntegralGlobalModelStatement`). The third,
needed only in the division case, is properness of the generic fibres
(`IntegralGenericProperStatement`).
[Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5 (1992)](https://doi.org/10.1090/S0894-0347-1992-1124982-1)
describes the prime-local PEL moduli problem in §5 and its level coverings in §6; at a fixed
prime he obtains smoothness from deformation theory and, in the division case, properness
from the valuative criterion. The reduction here argues differently: it spreads properness
and smoothness from the generic fibre of a common model over `S`-integers to the prime-local
bases, by EGA IV₃ 8.10.5(xii) and IV₄ 17.7.8(ii), through the Library's
`exists_primesBelow_isProper` and `exists_primesBelow_smooth`.

## Statements

- `IntegralGlobalModelStatement D C P h compatibility`: for every small rational level `U₀`
  there are a finite set `S` of finite places of `K` and a scheme `X`, locally of finite type
  and quasi-compact over the `S`-integers of `K`, with the following property. Let `p` be a
  prime not below `S` (`primesBelow K S`). Let `Dat` be a prime-local datum with hyperspecial
  level `Kp`, and let `Kaway` be a subgroup of the prime-to-`p` points. Assume they satisfy
  the two hypotheses of `IntegralModelAlmostAllPrimesStatement`: the splitting of `U₀` as
  `Kp × Kaway`, and `Dat.order` being the localization at `p` of
  `D.harrisHodgePELIntegralOrder C`. Then the base change of `X` to `𝒪_K ⊗ ℤ_(p)` (along
  `integerToPrimeLocal`) is isomorphic over `𝒪_K ⊗ ℤ_(p)` to the scheme of an
  `IntegralRepresentation` at some sufficiently small tame level. The set `S` and the scheme
  `X` depend on `U₀`; the tame level and the representation may also depend on `p`, `Dat`,
  `Kp`, `Kaway` and the splitting. A natural candidate for `X` is the moduli scheme of the
  PEL problem at level `U₀` over an open subscheme of good primes satisfying the conditions
  of Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, §1.4.1 (among them
  that the discriminant of the chosen order and the index of the lattice in its dual are
  invertible). The identification of its base changes with representing schemes of the
  localized Harris functors is part of the hypothesis, not proved here.
- `IntegralGenericProperStatement D C P h compatibility`: if `D` is a division algebra, then
  for every prime `p`, every prime-local datum admitting a hyperspecial level and every
  representing scheme `R` at a sufficiently small tame level, the generic fibre
  `pullback.snd R.structureMap (primeLocalGenericMap K p)` is proper.

Both are hypotheses of the reduction. This module does not prove them.

## The reduction

`integralModelAlmostAllPrimes_of_globalModel` proves `IntegralModelAlmostAllPrimesStatement`
from `IntegralRepresentabilityExistenceStatement` at every prime and every datum, together
with the two statements above. Fix `U₀`, and take `S` and `X` from the model statement.

- If no prime `p` outside `primesBelow K S` carries data satisfying the hypotheses, the
  conclusion holds vacuously with the finite set `primesBelow K S`.
- Otherwise fix such a prime `p₀` and the representing scheme `R₀` that the model gives. The
  morphism `Spec K ⟶ Spec` of the `S`-integers factors through `Spec (𝒪_K ⊗ ℤ_(p₀))`
  (`primeLocalGenericMap_comp_integerToPrimeLocal`). So the generic fibre of `X` is
  isomorphic to the generic fibre of `R₀`, which is smooth by
  `IntegralRepresentation.smooth_genericFibre`. In the division case it is also proper by
  `IntegralGenericProperStatement`. This transfer is `generic_of_representation`. The
  spreading theorems `exists_primesBelow_smooth` and `exists_primesBelow_isProper` give a
  finite set of primes outside which the base change of `X` to `𝒪_K ⊗ ℤ_(p)` is smooth (and
  proper in the division case).
- For a prime `p` outside that set and data satisfying the hypotheses, the representing
  scheme `R₁` given by the model is isomorphic to that base change, so its structure
  morphism is smooth (and proper in the division case) by `representation_of_model`. Then
  `integralRepresentability_of_smooth_at_level` and
  `integralDivisionProper_of_isProper_at_level` carry this to every sufficiently small tame
  level. The finite étale statement is `integralLevelMapFiniteEtale`.

The field `K` is a CM field because it is a totally complex quadratic extension of the
totally real field `E` (`IsCMField.ofCMExtension`); `IntegralRepresentation.smooth_genericFibre`
needs this instance.

## Auxiliary lemmas

For a morphism property respecting isomorphisms, the module proves:

- `overIso_hom_iff`: the property holds for the structure morphisms of isomorphic objects of
  `Over T` simultaneously.
- `overPullback_map_toBase_comp_snd` and `overPullback_map_toBase_iff`: the base change of
  `X ⟶ 𝟙 T` in `Over T` along `g` differs from `pullback.snd X.hom g` by the isomorphism
  `pullback (𝟙 T) g ≅ T'`.
- `pullback_snd_comp_iff`: base change along a composite `a ≫ b` is base change along `b`
  followed by base change along `a` (`Over.pullbackComp`).
