# A coinvariant scalar for a reducible induction from a two-block covered Levi

Setting: `F` is a nonarchimedean local field and `n` a natural number. The module restates
`kpAdjacentInduction_exists_coinvariant_scalar` (module `KPAdjacentCoinvariantScalar`) for
the relative induction from the covered Levi of a two-block shape to the whole cover, at a
rank `s` that is only propositionally equal to `2 d`.

## Declarations

- `kpRootShape_univ_length`: for `0 < r`, the standard shape `kpRootShape r univ` of the set
  of all simple roots of `GL_r` has exactly one block.
- `univ_eq_leviRootSubsetEquiv_adjacentMerge_two`: for `0 < d`, the set of all simple roots
  of `GL_{2d}` is the root set (`BlockShape.leviRootSubsetEquiv`) of the shape obtained from
  the uniform shape `(d, d)` by merging its two blocks (`BlockShape.adjacentMerge` at
  `k = 0`).
- `kpPairInduction_exists_coinvariant_scalar`: the main theorem below.

## The main theorem

`kpPairInduction_exists_coinvariant_scalar` assumes:

- `0 < d` and `2 d = s`; `σ` is a central 2-cocycle on `GL_s(F)` with values in the
  `n`-th roots of unity, with splitting data `D`, and `(n : F) ≠ 0`;
- `I₂ ⊆ J₂` are root subsets of `GL_s` with `J₂` the set of all simple roots;
- `B₂` is the standard shape of `I₂` (`kpRootShape s I₂ = B₂`), with two blocks, each of
  size `d`;
- `κ`, `H`, `c` and `m` are block covers, a pairing, an integer and a map of extensions
  from `blockLeviCocycle B₂ κ H c` to `σ` over the identity of the coefficients and the
  Levi embedding of `B₂`, as used by `coveredLeviBlockScalarPower`;
- `Y` is an irreducible smooth representation of the covered Levi `leviPreimage B₂ σ` of
  the shape `B₂`, whose pullback along `kpShapeLeviEquiv` to `M̃_{I₂}` is cuspidal
  (`IsKPStandardCuspidal`) and has relative induction (`kpLeviInduction`) to `M̃_{J₂}`
  that is not irreducible;
- `e` is an exponent killing every `n`-th root of unity, `a ∈ Fˣ`, and the lifted block
  scalar powers `coveredLeviBlockScalarPower B₂ σ κ H c m e i a` of the two blocks act on
  `Y` by scalars `zs i` that are distinct (`zs` injective);
- `i₀` is a block and `z' ∈ M̃_{J₂}` has underlying element the block scalar power of
  block `i₀`.

The conclusion: some invariant subspace `V ≠ 0` of the relative induction and some
`c' ∈ ℂ` satisfy `V(z') w - c' w ∈ relations` for every `w ∈ V`, where the relations are
those of the `Ũ_{I₂} ∩ M̃_{J₂}`-coinvariants of `V` with the trivial character.

## Proof

After substituting `s = 2 d`, the shape `B₂` is the uniform shape `(d, d)`
(`BlockShape.ext_of_size`), `I₂` is its root set, and `J₂` is the root set of the merge of
its two blocks (`univ_eq_leviRootSubsetEquiv_adjacentMerge_two`). The pullback `Yr` of `Y`
to `M̃_{I₂}` is irreducible (`CuspidalSupport.isIrreducible_comp_mulEquiv_iff`).

`Yr` is not isomorphic to its swapped word `kpAdjacentSwappedWord`: an equivalence would
give an isomorphism of `Y` with its conjugate by the lift `g` of the transposition of the
two blocks (`conjugation_pullback_kpShapeLeviEquiv_apply`). Since the block scalar powers
act on `Y` by distinct scalars, `mem_leviPreimage_of_blockScalarPower_eigenvalues` then
puts `g` in the covered Levi, so the transposition is trivial
(`kpUniformPermutationLift_mem_iff`), which is false.

The block scalar power of block `i₀`, read in `M̃_{I₂}` through `kpShapeLeviEquiv`, acts on
`Yr` by `zs i₀`, and its underlying element is that of `z'`
(`kpShapeLeviEquiv_symm_coe`). `kpAdjacentInduction_exists_coinvariant_scalar` with
`m = 2` and `k = 0` gives the conclusion.

## Origin

This is a derived restatement, not a statement of Kaplan, Lapid and Zou
(doi:10.1090/ert/659). It prepares the input of
`kpAdjacentInduction_not_isIrreducible_of_mergedBlock` from the reducibility of the
induction of two cuspidal representations of `GL_d` covers (their Proposition 6.10(2)),
read on the cover of a merged block of size `2 d`. It serves the segment formulas of their
Proposition 7.2.
