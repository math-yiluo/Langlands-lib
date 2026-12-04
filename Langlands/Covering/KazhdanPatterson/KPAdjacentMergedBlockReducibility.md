# Reducibility of an adjacent relative induction from the cover of the merged block

Setting: as in `KPAdjacentBlockReducibility`. `F` is a nonarchimedean local field, `σ` a
central 2-cocycle on `GL_{md}(F)` with values in the `n`-th roots of unity, with
splitting data `D`, and `(n : F) ≠ 0`. `I` is the root subset of the uniform shape with
`m` blocks of size `d > 0`. `J` is a root subset equal to that of the shape merging
blocks `k` and `k + 1` (hypothesis `hJ`, with `k + 1 < m`), and `hIJ : I ⊆ J`.

The refinement data are as in `KPMergedBlockExtension`. `S` refines the block shape of
`J` and flattens to the shape of `I` (`hI`). The covers `κ`, the pairing `H`, the integer
`c` and the comparison `mp` relate the block Levi cocycle of `J` to `σ`, with splitting
data `Dᵢ` for the twisted block covers. `j` is a block of `J` with twisted cover `σⱼ`,
and `I₂` is a root subset whose shape is `S j` (`hI₂`).

## The theorem

`kpAdjacentInduction_not_isIrreducible_of_mergedBlock` assumes:

- every block of `J` other than `j` is unrefined (`hsingle`);
- `I₂ ⊆ J₂`, and the covered Levi `M̃_{J₂}` is the whole cover of block `j` (`hJ₂`);
- `X` is a cuspidal smooth representation of `M̃_I` with a nonzero vector `v₀`;
- `z ∈ M̃_I` is central in `M̃_I` and acts on `X` by `a` and on its swapped word
  `kpAdjacentSwappedWord` by `b`, with `a ≠ b`;
- `Y` is an irreducible smooth representation of `M̃_{I₂}` with an injective linear map
  `h : Y → X` satisfying `h(Y(g) w) = X(ι g) h(w)` along `mergedBlockLeviInclusion`;
- `V` is a nonzero invariant subspace of the relative induction `i^{J₂}_{I₂} Y`, and
  `z₂ ∈ M̃_{J₂}` has image `z` under `mergedBlockInclusion` (as elements of the cover);
- `V(z₂) w - c' w` lies in the `Ũ_{I₂}`-coinvariant relations of `V` for every `w ∈ V`.

The conclusion is that `i^J_I X` is not irreducible.

## Proof

`exists_injective_mergedBlockIntertwiner` gives an injective intertwiner `f` from
`i^{J₂}_{I₂} Y` to the restriction of `i^J_I X` along `ι = mergedBlockInclusion`, and
its restriction to `V` is nonzero. The factorization `M̃_J = (M̃_I ∩ M̃_J) · ι(M̃_{J₂})`
comes from `exists_refinedLevi_mul_coveredLeviBlockInclusion` and `hI`, and
`mergedBlockInclusion_mem_kpStandardUnipotent` carries the relative radical of the
block cover into that of `M̃_J`. After substituting `J`,
`kpAdjacentInduction_not_isIrreducible_of_blockIntertwiner` applies with `L = M̃_{J₂}`,
`U₂ = Ũ_{I₂} ∩ M̃_{J₂}` and the representation of `M̃_{J₂}` on `V`.

## Origin

This combines the block extension of `KPMergedBlockExtension` with the derived scalar
criterion of `KPAdjacentBlockReducibility`; it is not a statement of the paper. It
reduces the reducibility of an adjacent relative induction of a segment tensor to a
statement about the cover of the merged block alone. There the relevant reducibility
is that of `(ρ × ρν^{±s_ρ})_ω` for a genuine irreducible cuspidal representation `ρ` and
a compatible character `ω` (Kaplan, Lapid and Zou, doi:10.1090/ert/659,
Proposition 6.10(2)). The theorem itself does not use that result: it takes as
hypotheses the nonzero invariant subspace `V` of the block induction and the scalar `c'`
on its coinvariants. It serves the segment formulas of their
Proposition 7.2.
