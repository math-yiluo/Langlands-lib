# Regular central characters from distinct block-scalar eigenvalues

Let `M̃ = leviPreimage B σ` be the covered Levi subgroup of a Kazhdan–Patterson
cover of `GL_{md}` for the uniform block shape `B = (d, …, d)` with `m` blocks.
Let `M̃_I` be the covered standard Levi of the root subset
`I = leviRootSubsetEquiv (md) B`. The `n`-th power of a lifted scalar `a` in
block `i` is central in `M̃` (`coveredLeviBlockScalarPower_mem_center` in
`KPSegmentBlockScalar`). The canonical lift of a block permutation `e` conjugates the central element of
block `i` to the central element of block `e i`.

This module shows the following. Suppose these central elements act on a
nonzero representation by pairwise distinct scalars, for one fixed `a`. Then
its central character on `M̃_I` separates the conjugation actions of distinct
block permutations, which is the regularity condition
`IsKPUniformRegularCharacter` of `KPRegularUniformInduction`. There, this
regularity makes induction from `M̃_I` of an irreducible cuspidal
representation have an irreducible socle of multiplicity one.

## Declarations

- `kpShapeLeviEquiv_coe`: for `kpRootShape r I = B`, the identification
  `kpShapeLeviEquiv σ D I hB : M̃_I ≃ₜ* leviPreimage B σ` does not move
  elements of the cover.
- `rootsOfUnity_pow_self`: every element `z` of `rootsOfUnity n F` satisfies
  `z ^ n = 1`.
- `kpUniformBlockScalarCenter hd σ κ H c mB i a` is the element
  `coveredLeviBlockScalarPower B σ κ H c mB n i a` of the uniform covered
  Levi, viewed as an element of the center of `M̃_I`. Here `mB` is a
  comparison of the block Levi cocycle with `σ`.
  `coe_kpUniformBlockScalarCenter` records that its value in the cover is the
  lifted block scalar power.
- `kpUniformCenterConj_blockScalarCenter`: conjugation by the canonical lift
  `kpUniformPermutationLift hd σ e`, in the form `kpUniformCenterConj`, maps
  the central element of block `i` to that of block `e i`.
- `centralCharacter_kpUniformBlockScalarCenter`: let `τ` be a nontrivial
  smooth representation of the uniform covered Levi on which the lifted block
  scalar power of block `i` acts by the scalar `z`. Let `χ` be a central
  character of the pullback of `τ` to `M̃_I` along `kpShapeLeviEquiv`. Then
  `χ` takes the value `z` at `kpUniformBlockScalarCenter hd σ κ H c mB i a`.
- `isKPUniformRegularCharacter_of_blockScalarPower`: let `τ` be a nontrivial
  smooth representation of the uniform covered Levi and `a ∈ F^×`. Suppose
  that for every block `i` the lifted block scalar power
  `coveredLeviBlockScalarPower B σ κ H c mB n i a` acts on `τ` by a scalar
  `z i`, and that `i ↦ z i` is injective. Then every central character `χ` of
  the pullback of `τ` to `M̃_I` satisfies `IsKPUniformRegularCharacter hd σ χ`.
- `isKPUniformRegularCharacter_of_blockScalarPower_of_isIrreducible` is the
  same statement for an irreducible `τ`, which is nontrivial.

## Proof

The central element of block `i` lies in `M̃_I` because `M̃_I` is
`leviPreimage (kpRootShape (md) I) σ` and `kpRootShape (md) I = B`. It
commutes with `M̃_I` by `coveredLeviBlockScalarPower_mem_center`, whose
exponent hypothesis is `rootsOfUnity_pow_self`. Conjugation by the canonical
lift of `e` is `kpUniformPermutationLift_inv_conj_blockScalarPower` of
`RefinedCoveredInnerScalar`, read on values.

Take a nonzero vector `v`. The pullback of `τ` acts on `v` by the central
element of block `i` through `τ` of its image under `kpShapeLeviEquiv`, which
is the lifted block scalar power. So `χ(w_i) • v = z i • v` for that central
element `w_i`, and `χ(w_i) = z i`. Now let `e`, `e'` be block permutations
whose conjugations agree under `χ`. Evaluating at `w_i` gives
`χ(w_{e i}) = χ(w_{e' i})`, so `z (e i) = z (e' i)`. Injectivity of `z` gives
`e i = e' i` for every `i`, so `e = e'`.
