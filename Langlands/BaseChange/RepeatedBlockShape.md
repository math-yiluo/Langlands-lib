# Repeated block shapes `α^e` and their parahoric subgroups

`Langlands.BaseChange.RepeatedBlockShape` proves
`repeatedBlockShape : RepeatedBlockShapeStatement`, together with the lemmas it collects.

## Setting

A block shape `α : BlockShape s` is an ordered composition `(α_1, …, α_t)` of `s`
(`t = α.length`). In Lean the blocks are numbered from `0`: block `i` (for `i < t`) has size
`α.size i = α_{i+1}`, and `blockIndex α k` is the zero-based number of the block containing the
coordinate `k`. The Library's `BlockShape.startN` (module
`Langlands.Representation.Classification.MaximalConePolygon`) gives the first coordinate after the
blocks numbered below a given number, and its `blockIndex_spec` and `blockIndex_eq_iff` say that the
block of `k` is the block `i` with `startN i ≤ k < startN i + α.size i`. All block numbers below
are zero-based.

`F` is a non-archimedean local field with uniformizer `ϖ` (`hϖ : Irreducible ϖ`) and
`n = m + 1`. The module `Langlands.BaseChange.CompositionParahoric` provides the rotation
`iwahoriRotation hϖ m` (the matrix `ζ` with ones on the superdiagonal and `ϖ` in the lower left
corner), the predicate `IsShiftPeriodic B s t'` and the theorem
`iwahoriRotation_pow_conj_mem_J0_iff`: if `s ≤ n` and `IsShiftPeriodic B s t'`, then conjugation
by `ζ^s` preserves `J0 F (blkOf B)`, the parahoric subgroup of the block shape `B`.

## Definitions

- `repeatShape α e N hN`, for `α : BlockShape s` and `hN : e * s = N`, is the block shape of `N`
  with `e t` blocks whose block `j` has size `α_{(j mod t) + 1}`: the blocks of `α` repeated `e`
  times in order. Its sizes add up to `e s = N` by reindexing the blocks through
  `Fin e × Fin t` (`finProdFinEquiv`).

## Statement

`RepeatedBlockShapeStatement` says: for every such `F`, `ϖ`, natural numbers `m`, `s`, `e`, a
block shape `α` of `s` with `t` blocks and `e s = m + 1`,

1. if `s > 0`, every coordinate `k` of `{0, …, m}` lies in the block with zero-based number
   `⌊k / s⌋ · t + i` of `α^e = repeatShape α e (m + 1) hN`, where `i = blockIndex α (k mod s)` is
   the zero-based number of the block of `α` containing `k mod s` (`blockIndex_repeatShape`);
2. `IsShiftPeriodic α^e s t` holds (`isShiftPeriodic_repeatShape`);
3. `ζ^s g ζ^{−s} ∈ J0 F (blkOf α^e) ↔ g ∈ J0 F (blkOf α^e)` for every `g ∈ GL_n(F)`
   (`iwahoriRotation_pow_conj_mem_J0_repeatShape_iff`).

The module also proves `size_repeatShape` (block `q t + r` of `α^e` has the size of block `r` of
`α`) and `startN_repeatShape`: for `q < e` and `r ≤ t`, the first coordinate after the blocks of
`α^e` numbered below `q t + r` is `q s + startN α r`.

## Proof

Starts of blocks. Write `R = α^e`. For a fixed copy `q < e` with `startN R (q t) = q s`,
induction on `r ≤ t` gives `startN R (q t + r) = q s + startN α r`: the case `r = 0` uses
`startN α 0 = 0`, and the inductive step adds the size of block `q t + r` of `R` on the left
(the Library's `startN_succ`), which is the size of block `r` of `α` added on the right. At
`r = t` this gives `startN R ((q + 1) t) = q s + s`, since `startN α t = s`
(`startN_of_length_le`); induction on `q` then gives `startN R (q t) = q s` for all `q ≤ e`
(`startN_repeatShape_mul`), and hence the formula for all `q < e`, `r ≤ t`.

Block index. Write `k = q s + k'` with `q = ⌊k / s⌋` and `k' = k mod s`; then `q < e` since
`k < e s`. Let `i = blockIndex α k'` be the zero-based number of the block of `α` containing `k'`, so
`startN α i ≤ k' < startN α i + α.size i` (`blockIndex_spec`; in the one-based list notation the
size is `α_{i+1}`). By the formula for the starts and `size_repeatShape`, the coordinate `k`
satisfies `startN R (q t + i) ≤ k < startN R (q t + i) + size (q t + i)`, so by
`blockIndex_eq_iff` it lies in block `q t + i` of `R`. This is part 1.

Periodicity. If `k + s < n`, then `⌊(k + s) / s⌋ = ⌊k / s⌋ + 1` and `(k + s) mod s = k mod s`,
so by part 1 the block index of `k + s` is that of `k` plus `t`. If `k + s ≥ n = e s`, then
`⌊k / s⌋ = e − 1`, and `k + s − n = k − (e − 1) s` is smaller than `s` with the same residue
as `k` modulo `s`; by part 1 its block index is the block `i` of `α` containing `k mod s`, and
`i + e t = ((e − 1) t + i) + t`, which is the second condition of `IsShiftPeriodic` with
`t' = t` (the number of blocks of `R` being `e t`). This is part 2.

Normalization. Since `e s = n` and `e ≥ 1`, `s ≤ n`; part 3 is
`iwahoriRotation_pow_conj_mem_J0_iff` applied to `R` and part 2.

## Relation to the source

Waldspurger (I 9) defines, for `e ≥ 1` and a partition `λ = (λ_1, …, λ_t)` of `n`, the partition
`λ^e = (λ_1, …, λ_t, λ_1, …, λ_t, …, λ_1, …, λ_t)` of `e n`, the sequence `λ_1, …, λ_t` being
repeated `e` times. `repeatShape α e N hN` is this construction for an ordered composition `α`
of `s` with `N = e s`. In IV 1 he remarks that, when `e` divides `n` and `α` is a composition of
`n/e`, the element `ζ^{n/e}` normalizes `I_{α^e}`; part 3 is this remark with `s = n/e`. Waldspurger
defines `I_{α^e}` as the preimage in `GL(n, 𝔬_F)` of the standard parabolic subgroup of
`GL(n, k_F)` with successive Levi blocks of sizes given by `α^e`. This preimage is
`J0 F (blkOf α^e)`: the Library's `J0_le_Kint` (module
`Langlands.BushnellKutzko.SplitTypeJacquet.StandardReduction`) places `J0 F (blkOf α^e)` inside
`GL(n, 𝔬_F)`, and its `red_mem_parabolic_iff` says that an element of `GL(n, 𝔬_F)` reduces into
the standard parabolic `(α^e).parabolic k_F` exactly when it lies in `J0 F (blkOf α^e)`
(equivalently, `toLin_mem_unitFiltration_zero_compositionChain_iff_red` of
`CompositionParahoric` states the same for the unit group of the composition chain). The
module does not formalize his further remarks in IV 1 that `⋃_{d ∈ ℤ} ζ^{dn/e} I_{α^e}` is a
subgroup with compact image in `PGL(n, F)`, nor the functions `f^{d,e}_α` defined from it.

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental*, Canad. J. Math. 43 (1991), I 9 (the partition `λ^e`, printed p. 855) and IV 1 (the
normalization of `I_{α^e}` by `ζ^{n/e}`, printed p. 862).

- `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
  `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`.
