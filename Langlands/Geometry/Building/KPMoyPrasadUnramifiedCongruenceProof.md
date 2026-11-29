# KP Proposition 8.5.16 at constant depth over the maximal unramified integers

Module `Langlands.Geometry.Building.KPMoyPrasadUnramifiedCongruenceProof`.
All declarations are at an arbitrary universe `u`.

## Statements

- `MaximalUnramified.BuildingData.exists_indivisiblePositiveRoots_injective_enumeration`: for
  building data `B` and a cocharacter `ν`, the indivisible relative roots positive on `ν`
  have an injective enumeration `Fin n → relativeRoots B.i` whose range, as characters, is
  `RelativeRoot.indivisiblePositiveRoots B.i ν`.
- `unramifiedMoyPrasadCongruence_of_multipliableBlocks`: the proposition
  `MultipliableRootBlockModelStatement` (module `MinimalCongruentFactorModels`: smooth
  models of the root blocks `U_{a,x,r}U_{2a,x,r}` of multipliable roots with their congruence
  subgroups) implies `UnramifiedMoyPrasadCongruenceStatement`, KP Proposition 8.5.16 at the
  constant depth `r` (Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023)): for
  every smooth model `M` of `H` over `𝒪 = fixedFieldIntegers F` with
  `M(𝒪) = G(K)ᵐᶜ_{x,r}` and every `n ≥ 1`, `M.congruenceSubgroupAt n = G(K)ᵐᶜ_{x,r+n}`.
- `unramifiedMoyPrasadCongruence : UnramifiedMoyPrasadCongruenceStatement`, the unconditional
  form: `unramifiedMoyPrasadCongruence_of_multipliableBlocks` applied to
  `multipliableRootBlockModel` (module `MultipliableRootBlockModels`), which proves
  `MultipliableRootBlockModelStatement`.

## Implemented proof

The enumeration lists the finite set of such roots through `Fintype.equivFin`, as
`exists_indivisiblePositiveRoots_enumeration` (module `SharpFixerBoundednessAssembly`) does
for the building data over `F`.

For the congruence statement, `exists_minimalCongruentDepthZeroCell` gives the depth-zero
model of `x` with a torus/root model family `A`. A generic cocharacter `ν`
(`IsSplitTorus.exists_genericCocharacter`) and injective enumerations of the indivisible
roots positive on `-ν` and on `ν` make the ordered multiplication of `A` an open immersion. Then
`TorusRootModelFamilyData.exists_minimalCongruentCell` (module `MinimalCongruentCell`) gives
depth-`r` factor models `N j` with maps `φ j : N j → M` whose ordered multiplication is an open
immersion into `M`; the `n`-th congruence subgroup of `N j` maps onto the factor set at depth
`r + n`.

- `M.congruenceSubgroupAt n ≤ G(K)ᵐᶜ_{x,r+n}`: by
  `exists_congruenceFactors_of_isOpenImmersion` (module `OrderedCellCongruence`) an element
  of the congruence subgroup is an ordered product of generic points of elements of the
  `n`-th congruence kernels of the `N j`. These lie in the factor sets at depth `r + n`, which
  lie in `G(K)ᵐᶜ_{x,r+n}` (`minimalCongruentFactorSet_subset`).
- `G(K)ᵐᶜ_{x,r+n} ≤ M.congruenceSubgroupAt n`: since `r + n > 0`,
  `minimalCongruentMoyPrasad_exists_orderedFactors` writes an element as an ordered product of
  elements of the factor sets at depth `r + n`. Each is the generic point of an element of the
  `n`-th congruence kernel of `N j`, and `orderedProduct_mem_congruenceSubgroupAt` puts the
  product in `M.congruenceSubgroupAt n`.
