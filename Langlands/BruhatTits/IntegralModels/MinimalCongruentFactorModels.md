# Factor models of the minimal congruent Moy–Prasad groups at constant depth

Module `Langlands.BruhatTits.IntegralModels.MinimalCongruentFactorModels`,
namespace `Langlands.BruhatTits.IntegralModels`.
All declarations are at an arbitrary universe `u`.

## Setting

`F` is a nonarchimedean local field, `K = inertiaFixedField F`, `𝒪 = fixedFieldIntegers F`,
and `B : MaximalUnramified.BuildingData F H` building data of an affine group `H` over `K`.
For an apartment point `x`, a relative root `a` and `r ≥ 0`,
`B.apartment.filtrationBlock x (fun _ => r) a` is the set `U_{a,x,r} U_{2a,x,r}` of KP
Definition 7.3.3(1) (module `FilteredRootProducts`; the second factor is trivial when `2a` is
not a root). For a torus centralizer (`hT`), `B.torusImageWith
(B.minimalCongruentTorusFiltration hT) r` is the image of `T(K)ᵐᶜ_r` in `H(K)` (module
`KPLocalMoyPrasadProductWith`).

Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023), build the model `𝒢_{x,r}` of
§8.5 from smooth models of these factors. For a nonmultipliable root, KP Proposition C.5.1
gives a model `𝒰_{a,x,r}` with `𝒰_{a,x,r}(𝔪^n) = U_{a,x,r+n}`. For a multipliable root the
model of the block `U_{a,x,r} U_{2a,x,r}` has `n`-th congruence subgroup
`U_{a,x,r+n} U_{2a,x,r+n}`. The congruence property of the torus filtration (KP
Definition B.5.3) gives the torus factor. This module records these factor models.

## Statements

- `MultipliableRootBlockModelStatement`: a proposition (this module does not prove it). For
  every nonarchimedean local field `F`, affine `G` over `K` with building data `C`, apartment
  point `x` and relative root `a` with `2a` a relative root, every affine representative
  `q : U → G` of the root subgroup of `a` and every `r ≥ 0`, there is a smooth model `M` of `U`
  over `𝒪` with geometrically connected fibres such that, as sets, the image of `M(𝒪)` under
  `q` is `U_{a,x,r} U_{2a,x,r}` and the image of the `n`-th congruence subgroup of `M` is
  `U_{a,x,r+n} U_{2a,x,r+n}` for every `n : ℕ+`. This is KP Proposition C.5.1 for
  multipliable roots at a constant depth.
- `MultipliableRootBlockKernelStatement`: a proposition (this module does not prove it). For
  a multipliable relative root `a`, every affine representative `q` of its root subgroup,
  depths `r ≤ s` in `ℝ≥0`, any two smooth models `M`, `M'` of `U` whose integral points map
  onto the blocks at depths `r` and `s`, and every homomorphism `M' → M` extending the
  identity, the kernel of the special-fibre map is smooth, connected and unipotent. This is
  the analogue for the block models of KP Lemma C.5.3 (printed p. 705), which is itself
  stated for the single-depth models `𝒰_{a,x,r}`. In the source, the block
  `U_{a,x,r} U_{2a,x,r}` has the model `𝒰_{a,x,r,r}` of Proposition C.5.1 (printed
  pp. 703–704), constructed by restriction of scalars from the models `X_{r,s}` of the
  unitary root group, and the kernel statement for the transitions
  `X_{r₂,s₂} → X_{r₁,s₁}` at independent depths `r₂ ≥ r₁`, `s₂ ≥ s₁` is Lemma C.4.4
  (printed p. 701).
- `MultipliableRootBlockDoubleStatement`: a proposition (this module does not prove it). For
  a multipliable relative root `a`, affine representatives `q : U → G` of the root subgroup of
  `a` and `q₂ : U₂ → G` of that of `2a`, a homomorphism `k : U₂ → U` with `k ≫ q = q₂`, a
  depth `r`, and smooth models `M` of `U` and `M₂` of `U₂` whose integral points map onto the
  block `U_{a,x,r} U_{2a,x,r}` and onto `U_{2a,x,r}`, every homomorphism `M₂ → M` extending
  `k` is a closed immersion. This is the statement, implicit in Kaletha–Prasad, *Bruhat–Tits
  theory: a new approach* (2023), Proposition C.5.1 and §8.5, that the model of `U_{2a,x,r}`
  is the closed subgroup scheme of the block model given by the double root.
- `exists_rootBlockModel`: assuming `MultipliableRootBlockModelStatement`, the same models
  exist for every relative root `a` of `B`, every affine representative `q` of its root
  subgroup and every `r ≥ 0`.
- `exists_minimalCongruentTorusFactorModel`: for a zero datum `E` whose torus represents the
  centralizer of the maximal split torus and every `r ≥ 0`, there is a smooth model of the
  torus `E.T` with geometrically connected fibres whose integral points map under `E.i` onto
  the image of `T(K)ᵐᶜ_r`, and whose `n`-th congruence subgroup maps onto the image of
  `T(K)ᵐᶜ_{r+n}`.

- `exists_minimalCongruentTorusFactorModel_unipotent`: for such `E` and `r > 0`, there is a
  smooth model of the torus `E.T` with unipotent special fibre whose integral points map under
  `E.i` onto the image of `T(K)ᵐᶜ_r`. (The statement records these three properties only.)

## Implemented proof

`exists_rootBlockModel` splits on whether `2a` is a root. If it is, the hypothesis applies.
If not, `hasNoHigherRoots_of_two_not_mem` shows that no multiple `n • a`, `n ≥ 2`, is a
root; the block is `U_{a,x,r}` because the doubled factor is trivial
(`doubleFiltration_of_not_mem`); and the models are those of
`exists_unramifiedRootModel_congruence_of_noHigherRoots` (module `RootFiltrationCongruence`).

`exists_minimalCongruentTorusFactorModel` takes the constructed model
`minimalCongruentModel` of the centralizer torus at depth `r` (module
`TorusFiltration.Construction`), smooth with geometrically connected fibres and integral
points `T(K)ᵐᶜ_r`, and retargets it along the inverse of the isomorphism
`isoOfIsRepresentedBy` between the torus of `E` and the centralizer, both of which represent
the centralizer functor. Under this isomorphism `E.i` corresponds to the centralizer
inclusion. Its congruence subgroups are those of the original model mapped along the
isomorphism (`retarget_congruenceSubgroupAt`), and
`congruenceSubgroupAt_eq_minimalCongruentPoints` (module `TorusFiltration.Lie`) identifies the
latter with `T(K)ᵐᶜ_{r+n}`.

`exists_minimalCongruentTorusFactorModel_unipotent` uses the same retargeted model: retargeting
keeps the integral group scheme, so its special fibre is that of `minimalCongruentModel`, which
is unipotent by `minimalCongruentPositiveUnipotent` (module `TorusFiltration.PositiveUnipotentProof`).
