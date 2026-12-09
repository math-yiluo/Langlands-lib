# Integral Harris representations by base change from `S`-integers

This module reduces `IntegralGlobalModelStatement` (stated in
`HarrisKottwitzIntegralModelAssembly`) to `IntegralUniformModuliStatement`. The latter asks
for a moduli problem over a ring of `S`-integers of `K`: a functor representable by a scheme of
finite type over the `S`-integers, whose restriction to each prime-local base is the integral
Harris moduli functor. The link is the formal fact that representing objects are compatible
with base change. If `X` represents `F` over `Spec R`, then for `R → R'` the base change
`X ×_R R'` represents the restriction of `F` to schemes over `R'`. This is the adjunction
between `Over.map` and `Over.pullback` (Mathlib's `Over.mapPullbackAdj`) evaluated on points.

A natural source of such a moduli problem is the PEL moduli problem with principal level
structure, defined through a fixed order and a fixed lattice, over the ring obtained from
`𝒪_K` by inverting the level and the primes where these are not self-dual or not maximal.
Compare Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5
(1992), §5, and Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, §1.4. This
module does not construct that moduli problem and does not prove
`IntegralUniformModuliStatement`.

## Declarations

- `LocallyNoetherianOver R`: the full subcategory of `Over (Spec R)` of locally Noetherian
  schemes. `PrimeLocalBases K p` is `LocallyNoetherianOver (𝒪_K ⊗ ℤ_(p))`.
- `LocallyNoetherianOver.restrict φ`: for a ring map `φ : R → R'`, a locally Noetherian
  scheme over `Spec R'` regarded over `Spec R` by composing with `Spec φ` (`Over.map`).
- `LocallyNoetherianOver.baseChange φ X`: for `R'` Noetherian and `X` locally of finite type
  over `Spec R`, the pullback `X ×_{Spec R} Spec R'` (`Over.pullback`). It is locally
  Noetherian because it is locally of finite type over the Noetherian scheme `Spec R'`
  (Mathlib's `LocallyOfFiniteType.isLocallyNoetherian`).
- `LocallyNoetherianOver.baseChangeHomEquiv φ X T`: morphisms `T ⟶ baseChange φ X` correspond
  to morphisms `restrict φ T ⟶ X`, by the hom-equivalence of `Over.mapPullbackAdj`.
- `LocallyNoetherianOver.baseChangeYonedaIso φ X`: the functor of points of `baseChange φ X`,
  lifted to `Type 1`, is isomorphic to the functor of points of `X` composed with
  `restrict φ`. Naturality is `Adjunction.homEquiv_naturality_left_symm`.
- `IntegralRepresentation.ofBaseChange hp X eX α`: let `X` be locally of finite type over
  the `S`-integers. Let `eX` identify the functor of points of `X` with a functor `F`. Let `α`
  identify the restriction of `F` along `integerToPrimeLocal K S p hp` with the integral
  Harris moduli functor at a tame level `U`, for a prime `p` not below `S`. Then the base
  change of `X` to `𝒪_K ⊗ ℤ_(p)` with the composite isomorphism is an
  `IntegralRepresentation` at `U`.
- `IntegralUniformModuliStatement D C P h compatibility`: for every small rational level
  `U₀`, there are a finite set `S` of finite places of `K`, a scheme `X` and a functor `F`.
  The scheme `X` is locally Noetherian, locally of finite type and quasi-compact over the
  `S`-integers. The functor `F` is defined on locally Noetherian schemes over the
  `S`-integers and is represented by `X`. Let `p` be a prime not below `S` (`primesBelow K S`).
  Let a prime-local datum `Dat`, a hyperspecial level `Kp` of it and a subgroup `Kaway` of
  the prime-to-`p` points satisfy the two hypotheses of
  `IntegralModelAlmostAllPrimesStatement`: `U₀` splits as `Kp × Kaway`, and `Dat.order` is
  the `ℤ_(p)`-span of `D.harrisHodgePELIntegralOrder C`. Then for some sufficiently small tame
  level `U`, the restriction of `F` to `PrimeLocalBases K p` is isomorphic to the integral
  Harris moduli functor `integralLevelFunctor Dat P hAway compatibility U`. The tame level
  may depend on `p` and on the data.
- `integralGlobalModel_of_uniformModuli`: `IntegralUniformModuliStatement` implies
  `IntegralGlobalModelStatement`, with the same `S` and the scheme of `X` as the model; the
  representation at `p` is `IntegralRepresentation.ofBaseChange`, whose scheme is by
  definition the base change of `X`.

Every declaration depends only on the standard axioms `propext`, `Classical.choice` and
`Quot.sound`.
