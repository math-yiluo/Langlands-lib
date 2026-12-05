# Reducibility of the adjacent relative inductions of a segment tensor

This module proves `KPSegment.adjacentInduction_not_isIrreducible`. For a segment
`Δ = [a, b]_ρ` whose step is the reducibility exponent of its base, take a segment tensor `τ` on
the covered Levi of the uniform shape `(r, …, r)`. Its relative induction to the covered standard
Levi of the merge of two adjacent blocks is not irreducible. Several smaller results lead up to
it.

## Combinatorics of the merged shape

`t`, `r`, `k` are natural numbers with `0 < r` and `k + 1 < t`. `C` is a block shape of `t r`
equal to the merge `(uniform t r).adjacentMerge k hk` of blocks `k` and `k + 1`.

- `exists_adjacentMerge_pairSlot`: `C` has a block `j` with `j = k` and size `r + r`.
- `exists_adjacentMerge_pairRefinement`: for such a block `j`, `C` has a refinement `S` with
  `C.flatten S = uniform t r`, one-block shapes `S i` for `i ≠ j`, and `S j = ofPair r r`. It is
  the adjacent refinement `adjacentRefinement` of the uniform shape.
- `ofPair_index_cases`: the blocks of `ofPair r r` are `0` and `1`.
- `coverScalarPower_mem_determinantPowerPreimage`: for a central 2-cocycle `γ` on `GL_r(F)`,
  the lifted scalar power `coverScalarPower γ e a` lies in the preimage of the matrices whose
  determinant is an `e`-th power.

## Block inclusions

Setting (section `BlockInclusion`): `σ` is a central 2-cocycle on `GL_N(F)` with coefficients
the `n`-th roots of unity. `I ⊆ J` are sets of simple roots, and `S` refines the shape of `J`
to the shape of `I`. Further data are block cocycles `κ`, a pairing `H`, an integer `c`, and a
comparison `m` of the block Levi cocycle with `σ`. In block `j`, the set `I₂` has shape `S j`.

- `exists_blockLeviInclusion`: the block inclusion `coveredLeviBlockInclusion` of the cover of
  block `j` restricts to a homomorphism `ι` from the covered Levi of the shape of `I₂` to the
  covered Levi of the shape of `I`. It agrees with the block inclusion on underlying elements.
- `coe_mergedBlockInclusion_apply`: on underlying elements, the inclusion
  `mergedBlockInclusion` of a covered standard Levi of block `j` into `M̃_J` is the block
  inclusion.

## Lifted block scalar powers on the pair

Setting (section `PairScalars`): `K s` are central 2-cocycles on `GL_s(F)`, and
`G s = (K s).pointwiseMul (determinantTwist H c)`. `m` and `m₂` are comparisons for the uniform
shape of `GL_{tr}` and for `ofPair r r` of `GL_s` (`r + r = s`). `ι` maps the covered Levi of
`ofPair r r` to that of the uniform shape. The conditions `hι₀` and `hι₁` say that `ι` composed
with the inclusion of block `0` (resp. `1`) of the pair is the inclusion of block `k`
(resp. `k + 1`), on elements over matrices with `n`-th power determinant.

- `pairBlockScalarPower_map`: `ι` carries the lifted block scalar power
  `coveredLeviBlockScalarPower` of block `i` of the pair to that of block `k + i` of the
  uniform shape.
- `pairBlockScalarPower_action`: let `h` be an injective linear map from a representation `ρY`
  of the pair Levi to a representation `ρτ` of the uniform Levi, with
  `h (ρY g v) = ρτ (ι g) (h v)`. If the lifted block scalar power of block `i'` acts on `ρτ` by
  `zU i'`, then that of block `i` of the pair acts on `ρY` by `zU (k + i)`.

## A scalar on the coinvariants of a pair induction

Setting (section `PairInduction`): `F` is a nonarchimedean local field, and `n` satisfies
`(n : F) ≠ 0` and `hA` (`a ^ n = 1` for every `n`-th root of unity `a`). The covers are
`G s` as above, with splitting data `D s` and a faithful coefficient character `ε`.

`exists_pairInduction_coinvariant_scalar` assumes:

- `ρ` is a genuine representation of the cover of `GL_r(F)`; it is quasicuspidal, and `s₀` is
  its reducibility exponent (`IsKPReducibilityExponent`, which includes `s₀ > 0`);
- `x' = x + s₀`;
- `Y` is a metaplectic tensor product, for `m₂` and a central character `ω₂`, of
  `(ρ ν ^ x, ρ ν ^ x')` (`kpTwoBlockTwistMember`) on the covered Levi of `ofPair r r`;
- the lifted block scalar powers of the two blocks act on `Y` by the values `zs i` of an
  injective function `zs`;
- `z'` is an element of the whole cover of `GL_s` (the standard Levi of `Finset.univ`) equal to
  the lifted scalar power of block `0`, and `I₂` has shape `ofPair r r`.

It concludes that some nonzero invariant subspace `V` of the relative induction
`kpLeviInduction` of the pullback of `Y` to `M̃_{I₂}` (along `kpShapeLeviEquiv`) carries a scalar
`c'`. The element `z'` acts on the `Ũ_{I₂}`-coinvariants of `V` as `c'`: for every `w ∈ V`,
`z' w - c' w` lies in the coinvariant relations. The proof combines three Library results:

- `kpPairLeviInduction_not_isIrreducible`: the relative induction is not irreducible;
- `isKPStandardCuspidal_of_shape` with `kpMetaplecticTensor_quasicuspidal`: the pulled-back `Y`
  is cuspidal;
- `kpPairInduction_exists_coinvariant_scalar`: the subspace and the scalar.

## Transport along pullbacks

Setting (section `PullbackTransport`): topological groups `G₁`, `H₁`, `G₂`, `H₂`, with
isomorphisms of topological groups `e₁ : H₁ ≃ G₁` and `e₂ : H₂ ≃ G₂`.

- `smoothRepPullback_representation_apply`: the pullback `SmoothRep.pullback e A` acts by
  `g ↦ A(e g)`.
- `smoothRepPullback_isIrreducible_iff`: a pullback is irreducible exactly when `A` is.
- `pullbackLinearMap e₁ e₂ f` (definition): the linear map `f : A → B`, read between the
  pullbacks of `A` along `e₁` and of `B` along `e₂`. `pullbackLinearMap_injective` says it is
  injective when `f` is.
- `pullbackLinearMap_intertwining`: suppose `f` intertwines `A` with `B ∘ ι` for
  `ι : G₁ → G₂`, and `κ : H₁ → H₂` satisfies `ι (e₁ g) = e₂ (κ g)`. Then `pullbackLinearMap`
  intertwines the pullback of `A` with the pullback of `B` composed with `κ`.

## The transposed word

Setting (section `SwappedWord`): `σ` is a central 2-cocycle on `GL_{md}(F)` with splitting data
`D`, and `X` is a smooth representation of the uniform covered standard Levi.

`kpAdjacentSwappedWord_apply_eq_smul`: suppose `z` acts on every block-permutation conjugate
`kpUniformWord X e` by a scalar `f e`. Then `z` acts on the transposed word
`kpAdjacentSwappedWord X` at blocks `k`, `k + 1` by `f` of the adjacent transposition. The
proof identifies the transposed word with the conjugate by the transposition
(`kpAdjacentSwappedWordIso`, `kpUniformWordOneIso`).

## The main theorem

Setting (section `Segment`): `F` is a nonarchimedean local field, `[NeZero n]`, `(n : F) ≠ 0`,
and `hA` holds. The covers are `G s = (K s).pointwiseMul (determinantTwist H c)`, with splitting
data `D s` and a faithful coefficient character `ε`. `Δ` is a segment (`KPSegment`) with base
`ρ` on the cover of `GL_r`, step `Δ.exponent`, start `a` and `b - a + 1` positions; its
factors are `ρ ν ^ (Δ.exponent (a + i))`.

`KPSegment.adjacentInduction_not_isIrreducible` assumes:

- the pairing is skew, `H y x = (H x y)⁻¹`, and its radical `{x | ∀ y, H x y = 1}` is the
  subgroup of `n`-th powers;
- the torus law `G k (diag t, diag v) = torusPairing H c t v` holds for every `k`;
- a comparison `hmap s C` of the block Levi cocycle with `G s` is given for every `s > 0` and
  every block shape `C` of `s`;
- the step is positive, the base `ρ` is irreducible and quasicuspidal, and the step is the
  reducibility exponent of `ρ` (`IsKPReducibilityExponent`);
- `τ` is a metaplectic tensor product of the factors of `Δ`, for a comparison `m` and a central
  character `ω`, on the covered Levi of `Δ.shape`;
- `k + 1 < b - a + 1`.

It concludes that the relative induction `kpLeviInduction`, from the uniform covered standard
Levi to the covered standard Levi of `Δ.shape.adjacentMerge k`, of the pullback of `τ` along
`kpShapeLeviEquiv` is not irreducible.

## Proof

- Write `J` for the set of simple roots of the merged shape. The combinatorial lemmas give the
  merged block `j` of size `2r`, the refinement `S` and the set `I₂` of shape `(r, r)` in block
  `j`. `exists_blockLeviInclusion` gives the inclusion `ι` of the covered Levi of `(r, r)` into
  the uniform covered Levi. `coveredLeviBlockInclusion_ofPair_zero` and `_one` give the
  conditions `hι₀`, `hι₁`.
- The factors are irreducible (`kpRealPowerTwist_isIrreducible_iff`).
  `exists_blockPairTensor_embedding` gives a metaplectic tensor product `Y` of the members
  `k` and `k + 1` on the covered Levi of `(r, r)`, with an injective map `h : Y → τ` along `ι`.
- Take `a ∈ Fˣ` with `|a| < 1` (`exists_scalar_abs_lt_one`).
  `KPSegment.exists_geometric_scalarPower_eigenvalues` shows that the lifted scalar power of `a`
  acts on member `i` by `α β ^ i`, with `α ≠ 0` and `0 < β < 1`.
  `IsGenuineMetaplecticTensorProduct.blockScalarPower_action` shows that block `i` acts on `τ`
  by `α β ^ i`. By `pairBlockScalarPower_action`, block `i` of the pair acts on `Y` by
  `α β ^ (k + i)`. These two values are distinct.
- `exists_pairInduction_coinvariant_scalar` gives a nonzero invariant subspace `V` of the block
  induction and a scalar `c'` for the element `z'` over the lifted scalar power of block `0` of
  the pair.
- On the uniform side, `z` is the preimage of the lifted scalar power of block `k` in the
  uniform covered standard Levi. It is central (`KPSegment.blockScalarStandard_mem_center`). It
  acts on the pullback of `τ` by `α β ^ k`. It acts on the transposed word by `α β ^ (k + 1)`
  (`KPSegment.uniformWord_blockScalarPower_action` and
  `kpAdjacentSwappedWord_apply_eq_smul`).
- The image of `z'` in `M̃_J` is `z` (`pairBlockScalarPower_map`). The pullbacks of `Y` and of
  `h` satisfy the hypotheses of the Library's `kpAdjacentInduction_not_isIrreducible_of_mergedBlock`
  (`pullbackLinearMap_injective`, `pullbackLinearMap_intertwining`), and that theorem concludes.

## Origin

The reducibility is the case of two adjacent members in the proof of the segment formulas of
Kaplan, Lapid and Zou, Proposition 7.2 (doi:10.1090/ert/659). The input is the reducibility of
the two-cuspidal product of their Proposition 6.10(2), for a single genuine cuspidal `ρ` and
`ρ ν ^ {s_ρ}`. It is transported into the segment tensor by the block inclusion and the
metaplectic tensor products of their §4.2. The argument through central scalars on Jacquet
modules is internal to the Library.
