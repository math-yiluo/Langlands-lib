# The depth-zero model of a point with its ordered open cell

Module `Langlands.BruhatTits.IntegralModels.MinimalCongruentDepthZeroCell`,
namespace `Langlands.BruhatTits.IntegralModels`.
All declarations are at an arbitrary universe `u`.

## Setting

`F` is a nonarchimedean local field, `K = inertiaFixedField F` and `𝒪 = fixedFieldIntegers F`.
`H` is an affine group scheme over `K` with building data
`B : MaximalUnramified.BuildingData F H` whose centralizer `Z = Z_H(S)` of the maximal split
torus is a torus (`hT`), and `x` is an apartment point. `B.minimalCongruentMoyPrasad hT x 0`
is `G(K)_{x,0}` (module `KPMinimalCongruentMoyPrasadGroups`). A zero datum
`E : UnramifiedZeroDatum F H` (module `KPZeroSubgroups`) supplies a maximal torus, its torus
Iwahori subgroup and the subgroup `H(K)⁰`. `TorusRootModelFamilyData B E x {x} N`
(module `TorusRootModelFamily`) is a family of smooth models of the torus and of the root
groups with homomorphisms into a model `N`, and `orderedIntegralMultiplication aneg apos` is
its ordered multiplication: negative root factors, torus, positive root factors.

This packages, at a single point, Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023),
Theorem 8.3.2 and Theorem 8.3.13 (the smooth model with integral points `G(K)_{x,0}`) and the
open-immersion clause of Proposition 8.3.14(3), in the form used to refine the depth-zero
model to positive depth.

## Statements

- `rootFixerDepth_singleton_self`: for every relative root `a`,
  `B.apartment.rootFixerDepth a x {x} = 0`; so the root models of a family over the set
  `{x}` have integral points `U_{a,x,0}`.
- `exists_minimalCongruentDepthZeroCell`: there are a zero datum `E` whose torus represents
  the centralizer of the maximal split torus, a smooth model `N` of `H` over `𝒪` with
  `N.integralPoints = B.minimalCongruentMoyPrasad hT x 0`, and a family
  `A : TorusRootModelFamilyData B E x {x} N` such that for every generic cocharacter `ν`
  and all injective enumerations `aneg`, `apos` of the indivisible roots positive on `-ν`,
  respectively `ν`, the ordered multiplication `A.orderedIntegralMultiplication aneg apos`
  is an open immersion.

## Implemented proof

`rootFixerDepth_singleton_self` unfolds `rootFixerDepth` as the supremum of
`-(a(y - x))` over `y ∈ {x}`, which is `0`.

For the main theorem, `E` is `UnramifiedZeroDatum.withApartmentTorus B E₀` for the zero datum
`E₀ = UnramifiedZeroDatum.ofConnectedReductive`, and its torus represents the centralizer by
`withApartmentTorus_isRepresentedBy`. The theorem
`exists_unramifiedParahoricModel_of_torusInputs`, with its two torus inputs
`unramifiedTorusIwahoriModel` and `unramifiedTorusConnectedBound`, applied to `g = 1` and
`Ω = {x}`, gives relative-component model data whose neutral model is smooth with integral
points `E.zeroPoints ⊓ fixer(x)`. By
`UnramifiedZeroDatum.zeroPoints_inf_fixer_eq_moyPrasad_of_sharpComparison` with
`unramifiedZeroFixerSharpComparison`, this is `B.moyPrasad hT x 0`, which equals
`B.minimalCongruentMoyPrasad hT x 0` by `minimalCongruentMoyPrasad_zero`. The family and its
open cells are `unramifiedOrderedIntegralOpenCell` applied to the neutral model.
