# Character values of the toral part over the toral cover of a flat test algebra

Module: `Langlands.Ngo.CameralCharacterValues`, namespace `Langlands.Ngo.CameralValues`.

Setting: as in `Langlands.Ngo.CameralToralPart`: `k` a field, `G` an affine group scheme over
`Spec k` with split pinning `p` and maximal torus `T`, `b` an action of `G` on its Lie
algebra scheme representing the adjoint action, `χ` a characteristic map and `ε` a Kostant
section of `χ`. Write `X` for the character lattice of `T`, `B = toralAlgebra k X`,
`R = toralInvariants k p.rootDatum` and `d` for the root discriminant. The test object is a
commutative `R`-algebra `O` (also a `k`-algebra compatibly) with a point `a ∈ G(O)` that
fixes `baseValue p ε O`, the value of the section at the structure map `R → O`.

This is the construction of the character values of the regular centralizer on the cameral
cover in Ngô, *Le lemme fondamental pour les algèbres de Lie*, 2.4. Ngô obtains integrality
over `B ⊗[R] O` by normality of the cameral cover; here it comes from
`Langlands.Algebra.GroupLikeIntegrality`, using that the root forms are prime in `B` and that
the values are group-like.

## Definitions

- `left p O : B → B ⊗[R] O` and `right p O : O → B ⊗[R] O` are the two inclusions;
  `disc p O` is the image of `d`, `Cover p O` the localization of `B ⊗[R] O` at it, with
  localization map `coverMap p O` and canonical regular point
  `coverPoint p O : B → Cover p O`.
- `coverElement p O a`: the image of `a` in `G(Cover p O)`.
- `toralPart p ε O a ∈ T(Cover p O)`: a toral part (`IsToralPart`) of `coverElement p O a`
  at `coverPoint p O` when one exists (it does under the hypotheses below), and `1`
  otherwise.
- `coverValues p ε O a : Multiplicative X →* (Cover p O)ˣ`: the character values of
  `toralPart p ε O a` (`SplitCharacterPoint.valueHom`).
- `coverLift φ hφ : Cover p O → A'`: the extension of a map `φ : B ⊗[R] O → A'` with
  `φ(disc p O)` a unit.
- For `f : O →ₐ[R] O'`: `pairMap p f = id_B ⊗ f : B ⊗[R] O → B ⊗[R] O'` and
  `changeMap p f`, the composite with the localization map of `O'`.
- `pairLeft p O`, `pairRight p O : O → O ⊗[R] O`: the two inclusions.

## Statements

The hypotheses `hc : GoodCharacteristic k p.base`, `hb`, `hχ`, `hε` and `ha` (that `a`
fixes `baseValue p ε O`) are those of `exists_toralPart`.

- `isToralPart_toralPart`: `toralPart p ε O a` is a toral part of `coverElement p O a` at
  `coverPoint p O`.
- `value_coverLift_toralPart`, `isToralPart_coverLift`: for `φ : B ⊗[R] O →ₐ[k] A'`
  inverting `disc p O`, the image of the toral part under `coverLift φ hφ` has values the
  images of `coverValues`, and is a toral part of `φ(right a)` at `φ ∘ left`.
- `value_eq_coverLift`: for such `φ` and *any* toral part `t` of `φ(right a)` at
  `φ ∘ left`, `λ(t) = coverLift φ hφ (coverValues λ)` for every `λ ∈ X`.
- `changeMap_apply`, `changeMap_comp_left`, `changeMap_comp_right`, `changeMap_disc`,
  `isUnit_changeMap`, and `isToralPart_change`: transporting the toral part along
  `f : O →ₐ[R] O'` gives a toral part of the image of `f(a)` over `Cover p O'`.
- `algebraMap_cover_injective`: if `O` is flat over `R`, `B ⊗[R] O → Cover p O` is
  injective.
- `prime_toralLinear_root`: in good characteristic, each root form
  `toralLinear k (root i)` is prime in `B`.
- `distribBaseChange_symm_tmul_eq`: the identification
  `(B ⊗[R] O) ⊗[B] (B ⊗[R] O) ≅ B ⊗[R] (O ⊗[R] O)` sends `y ⊗ z` to
  `pairMap (pairLeft) y · pairMap (pairRight) z`.
- `exists_eq_of_mul`: if `O` is flat over `R`, `m : O →ₐ[R] O ⊗[R] O`, and `U ∈ Cover p O`
  satisfies `m_*(U) = (pairLeft)_*(U) · (pairRight)_*(U)` in `Cover p (O ⊗[R] O)` (the
  pushforwards being `coverLift (changeMap p _)`), then `U` is the image of some
  `g ∈ B ⊗[R] O` with `pairMap m g = pairMap (pairLeft) g · pairMap (pairRight) g`.
- `exists_algebraMap_eq`: if `O` is flat over `R` and
  `m(a) = pairLeft(a) · pairRight(a)` in `G(O ⊗[R] O)`, each value `coverValues λ` is the
  image of such a group-like `g ∈ B ⊗[R] O`.
- `exists_values`: under the same hypotheses there is
  `v : Multiplicative X →* (B ⊗[R] O)ˣ` with `v λ` mapping to `coverValues λ` and
  group-like for `m`, for every `λ`.
- `value_eq_of_algebraMap`: if `v ∈ B ⊗[R] O` maps to `coverValues λ`, then for every
  `φ : B ⊗[R] O →ₐ[k] A'` inverting `disc p O` and every toral part `t` of `φ(right a)` at
  `φ ∘ left`, `λ(t) = φ(v)`.

`SplitCharacterPoint.value_mul'` (namespace `Langlands.Ngo`) records that character values
of torus points are multiplicative in the point.

## Proof

`isToralPart_toralPart` is `exists_isToralPart` at the regular point `coverPoint p O`
(`isUnit_coverPoint`), with `act_right` rewriting the fixed-point hypothesis through
`sectionValue_left`. `coverLift` is `IsLocalization.Away.liftAlgHom`, and `coverLift_comp`
its universal property. `isToralPart_coverLift` is `IsToralPart.map`;
`value_coverLift_toralPart` is `SplitCharacterPoint.value_affineMap`; and
`value_eq_coverLift` combines both with `IsToralPart.unique` at the regular point `φ ∘ left`.
`isToralPart_change` is `isToralPart_coverLift` for `changeMap p f`.

`algebraMap_cover_injective`: `d ≠ 0` in the domain `B` in good characteristic
(`rootDiscriminant_ne_zero_of_goodCharacteristic`), so multiplication by `d` is injective
on the flat `B`-module `B ⊗[R] O` (`Module.Flat.isSMulRegular_of_isRegular`), and a
localization at a non-zero-divisor is injective. `prime_toralLinear_root` applies
`toralRootPrime` after choosing a splitting of `T`, which makes the character and
cocharacter lattices free of finite rank. `distribBaseChange_symm_tmul_eq` is checked on
pure tensors.

`exists_eq_of_mul`: write `U · disc^n = y` with `y ∈ B ⊗[R] O`. Pushing forward along `m`
and the two inclusions and using the hypothesis gives
`pairMap (pairLeft) y · pairMap (pairRight) y = pairMap m y · disc^n` in
`Cover p (O ⊗[R] O)`, hence in `B ⊗[R] (O ⊗[R] O)` by `algebraMap_cover_injective` (since
`O ⊗[R] O` is flat over `R`). Through `distribBaseChange_symm_tmul_eq` this says
`d^n · Δ y = y ⊗ y` for the `B`-linear map
`Δ : B ⊗[R] O → (B ⊗[R] O) ⊗[B] (B ⊗[R] O)` induced by `m`. Since `d^n` is a product of
powers of the prime root forms and `B ⊗[R] O` is flat over the domain `B`,
`GroupLikeIntegrality.exists_eq_prod_pow_smul` gives `y = d^n · g` with `Δ g = g ⊗ g`;
then `g` maps to `U` (cancel the unit `disc^n`) and is group-like for `m`.

`exists_algebraMap_eq`: `isToralPart_change` for `m`, combined with `IsToralPart.mul` for
the two inclusions and the hypothesis on `a`, gives two toral parts of the same element at
the regular point `coverPoint p (O ⊗[R] O)`; by `IsToralPart.unique` they agree, and taking
character values (`value_coverLift_toralPart`, `SplitCharacterPoint.value_mul'`) gives the
hypothesis of `exists_eq_of_mul` for `U = coverValues λ`.

`exists_values` chooses `g λ` from `exists_algebraMap_eq` for each `λ`. The map `λ ↦ g λ`
preserves `1` and products because its composite with the injective localization map is
`coverValues`, a homomorphism to units; `MonoidHom.toHomUnits` makes it a homomorphism to
units. `value_eq_of_algebraMap` is `value_eq_coverLift` followed by `coverLift_algebraMap`.
