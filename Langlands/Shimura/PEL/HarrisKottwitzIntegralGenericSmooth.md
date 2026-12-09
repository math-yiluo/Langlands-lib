# Smooth generic fibres of the integral Harris moduli schemes

Let `R` represent the integral Harris moduli functor at a tame level `U` over the
prime-local ring of integers `𝒪_K ⊗ ℤ_(p)` (an `IntegralRepresentation`), and suppose the
prime-local datum has a hyperspecial level `Kp`. If the structure morphism of `R` is locally
of finite type, `IntegralRepresentation.smooth_genericFibre` proves that the generic fibre
`R ×_{Spec 𝒪_K ⊗ ℤ_(p)} Spec K` is smooth over `K`. This is the characteristic-zero part of
the smoothness of the integral models, as in
[Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5 (1992), §5](https://doi.org/10.1090/S0894-0347-1992-1124982-1).
It needs neither a division algebra nor a small level.

## Results

- `surjective_map_of_iso`: if `F ≅ G` are functors to types and `G.map f` is surjective,
  then so is `F.map f`.
- `rationalProductPresheaf_map_specTestMap_surjective`: let `φ : B' → B` be a surjection of
  local Artinian rings whose kernel is killed by the maximal ideal of `B'`, and let
  `β : Spec B' ⟶ Spec K`. At every tame level `U`, restricting classes of
  `rationalProductPresheaf` (the rational Harris presheaf at the product level
  `Kp.productLevelFunctor.obj U`, after CM conjugation of the base) along the test morphism
  `specTestMap φ β` is surjective. Conjugating the base by `cmConjugationBaseMap E K` sends
  the test morphism over `β` to the test morphism over `β ≫ c`, up to identity
  isomorphisms of the test objects. So the restriction map factors as a bijection, the
  restriction map of the disconnected class tower for `β ≫ c`, and another bijection. The
  middle map is surjective by `disconnectedClassTowerPullback_specTestMap_surjective`
  (module `HarrisTaylorCMArtinianClassLifting`).
- `IntegralRepresentation.smooth_genericFibre`: the proof applies the infinitesimal lifting
  criterion `smooth_of_liftsArtinian` to `g' = pullback.snd R.structureMap g`, where
  `g = primeLocalGenericMap K p`. Let `α : Spec B ⟶ R ×_{𝒪_K ⊗ ℤ_(p)} Spec K` and
  `β : Spec B' ⟶ Spec K` be compatible with `Spec φ`. Composing `α` with the first
  projection gives a point `a` of `R` over the generic test base `Spec B`. The point `a` is
  a class of the integral moduli functor through `R.represents`. The comparison
  `genericFibreComparison` identifies the restriction of the integral functor to generic
  test bases (`genericBaseFunctor`) with `rationalProductPresheaf`. Through this natural
  isomorphism and `surjective_map_of_iso`, the previous result lifts `a` to a point
  `γ₀ : Spec B' ⟶ R` over `β ≫ g` whose restriction to `Spec B` is `a`. The required lift
  is `pullback.lift γ₀ β`.

The hypotheses `[IsCMField K]` and the prerequisite statements are those of
`genericFibreComparison`.
