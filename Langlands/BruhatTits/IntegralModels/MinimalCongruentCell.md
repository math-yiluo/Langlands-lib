# The ordered open cell of a smooth model of `G(K)ᵐᶜ_{x,r}`

Module `Langlands.BruhatTits.IntegralModels.MinimalCongruentCell`,
namespace `Langlands.BruhatTits.IntegralModels`.
All declarations are at an arbitrary universe `u`.

## Setting

`F` is a nonarchimedean local field, `K = inertiaFixedField F`, `𝒪 = fixedFieldIntegers F`,
`H` an affine group over `K` with building data `B` whose centralizer `Z` is a torus (`hT`),
and `x` an apartment point. `B.minimalCongruentMoyPrasad hT x r` is `G(K)ᵐᶜ_{x,r}` and
`B.minimalCongruentFactorSet hT x r o` the depth-`r` factor set: the image of `T(K)ᵐᶜ_r` for
`o = none`, the block `U_{a,x,r} U_{2a,x,r}` for `o = some a` (module
`KPMinimalCongruentMoyPrasadProduct`). `E` is a zero datum whose torus represents the
centralizer (`hrep`), `N₀` a model of `H` with a torus/root model family
`A : TorusRootModelFamilyData B E x {x} N₀`. For lists `aneg`, `apos` of roots,
`orderedIntegralIndex aneg apos` lists the indices `some (aneg j)`, then `none` (the torus),
then `some (apos j)`. In the statements below `aneg` and `apos` enumerate the indivisible
roots positive on `-ν` and on `ν` for a generic cocharacter `ν`, so the index list consists
of the indivisible negative roots, the torus and the indivisible positive roots.

In Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023), Theorem 8.5.2 (printed
p. 311), the model `𝒢_{x,f}` of a concave function `f` has the open cell
`∏_{a∈Φ^{-,nd}} 𝒰_{a,x,f} × 𝒯_{f(0)} × ∏_{a∈Φ^{+,nd}} 𝒰_{a,x,f}`, where the products run over
the non-divisible roots of each sign and, by §8.5.1 (printed pp. 310–311), `𝒰_{a,x,f}` is the
smooth model of the block `U_{a,x,f(a)} U_{2a,x,f(2a)}` (the second factor is trivial when
`2a` is not a root). Here `f` is the constant function `r`, so the factors are the models of
the blocks `U_{a,x,r} U_{2a,x,r}` and of `T(K)ᵐᶜ_r`. A divisible root `2a` has no factor of
its own: its root group is contained in `U_a`. KP construct the cell by
dilatation; here it is obtained for every smooth model with integral points
`G(K)ᵐᶜ_{x,r}`, by pulling back the depth-zero cell (module `OrderedCellPullback`). The block
models of multipliable roots are the hypothesis `MultipliableRootBlockModelStatement`.

## Statements

- `minimalCongruentFactorSet_subset`: every depth-`r` factor set lies in `G(K)ᵐᶜ_{x,r}`.
- `minimalCongruentFactorSet_antitone`: for `r ≤ s` the factor sets at depth `s` lie in
  those at depth `r`.
- `minimalCongruentMoyPrasad_antitone`: `G(K)ᵐᶜ_{x,s} ≤ G(K)ᵐᶜ_{x,r}` for `r ≤ s`.
- `minimalCongruentFactorSet_zero_some`: at depth zero the root factor set is `U_{a,x,0}`.
- `TorusRootModelFamilyData.genericMap_injective`: the generic factor maps of the family are
  injective on rational points.
- `TorusRootModelFamilyData.integralPoints_map_eq_factorSet_zero`: the integral points of the
  factor models of `A` map onto the depth-zero factor sets.
- `TorusRootModelFamilyData.exists_minimalCongruentFactorModel`: assuming
  `MultipliableRootBlockModelStatement`, for every index `o` and every `r ≥ 0` there is a
  smooth model of the factor group with geometrically connected fibres whose integral points
  map onto the factor set at depth `r` and whose `n`-th congruence subgroup maps onto the
  factor set at depth `r + n`.
- `TorusRootModelFamilyData.isOpenImmersion_minimalCongruentCell`: assume
  `N₀.integralPoints = G(K)ᵐᶜ_{x,0}`, a generic cocharacter `ν`, enumerations `aneg`, `apos`
  of the indivisible roots positive on `-ν` and on `ν`, and that the ordered multiplication
  of `A` for them is an open immersion. Let `r ≥ 0`, `M` a smooth model of `H` with
  `M.integralPoints = G(K)ᵐᶜ_{x,r}`, and `N j` smooth models of the factor groups (for the
  indices `orderedIntegralIndex aneg apos j`) whose integral points map onto the factor sets at
  depth `r`. Then for every family of homomorphisms `φ j : N j → M` extending the generic
  factor maps, the ordered multiplication of the `φ j` is an open immersion into `M`.
- `TorusRootModelFamilyData.exists_minimalCongruentCell`: assume
  `MultipliableRootBlockModelStatement` and the hypotheses of the previous item on
  `N₀`, `ν`, `aneg`, `apos` and `A`. Then for every `r ≥ 0` and every smooth model `M` of `H`
  with `M.integralPoints = G(K)ᵐᶜ_{x,r}` there are factor models `N j` as in
  `exists_minimalCongruentFactorModel` (for the indices
  `orderedIntegralIndex aneg apos j`) and homomorphisms `φ j : N j → M` extending the generic
  factor maps, whose ordered multiplication is an open immersion into `M`.

## Implemented proof

The factor-set lemmas are direct: the torus image and the root filtrations lie in the
generated group (`torusImageWith_le_moyPrasadWith`, `filtration_le_moyPrasadWith`), the
filtrations decrease (`minimalCongruentTorusFiltration_antitone`, `filtration_antitone`,
`moyPrasadWith_antitone`), and at depth zero the doubled root group `U_{2a,x,0}` lies in
`U_{a,x,0}` (`filtration_double_le_half`). Injectivity of the factor maps comes from the
monomorphisms underlying the representations of the centralizer and of the root subgroups.
The depth-zero factor sets: the torus model of `A` has integral points `T(K)⁰`, whose image is
the depth-zero centralizer image (`centralizerTorusImage_zero_eq_torusIwahoriImage`,
`minimalCongruentTorusFiltration_zero`); a root model has integral points
`U_{a,x,rootFixerDepth}` with `rootFixerDepth a x {x} = 0` (`rootFixerDepth_singleton_self`).
The factor models are `exists_minimalCongruentTorusFactorModel` and `exists_rootBlockModel`
(module `MinimalCongruentFactorModels`).

For `isOpenImmersion_minimalCongruentCell`, the smooth homomorphism extension over the
strictly Henselian ring `𝒪` (`fixedField_hasSmoothHomExtension`, `smoothHomExtension`) gives
transitions `τ j : N j → A.model`
over the identity (the depth-`r` factor sets lie in the depth-zero ones, and the factor maps
are injective), and `π : M → N₀` over the identity (`G(K)ᵐᶜ_{x,r} ≤ G(K)ᵐᶜ_{x,0}`). At
`r = 0` the factor models of `A` have the same integral points as the `N j`, and
`isOpenImmersion_orderedMultiplication_of_cellPullback` applies with
`exists_cellLift_of_integralPoints_le`. At `r > 0` every point of `G(K)ᵐᶜ_{x,r}` is an
ordered product of points of the factor sets (`minimalCongruentMoyPrasad_exists_orderedFactors`),
which are generic points of integral points of the `N j`, and
`isOpenImmersion_orderedMultiplication_of_factorization` applies. For
`exists_minimalCongruentCell`, the factor models are those of
`exists_minimalCongruentFactorModel`, and smooth extension gives `φ j : N j → M`, since the
factor sets lie in `G(K)ᵐᶜ_{x,r}`.
