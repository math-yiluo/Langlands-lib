# Iwahori contraction at elements diagonalized over an extension field

Module `Langlands.Representation.Jacquet.SplitIwahoriContraction`, namespaces
`Langlands.GeneralLinear.BlockShape` and `Langlands.Jacquet`.

## Statement

`SplitIwahoriContractionStatement` (universes `u` for `F`, `v` for `E`) concerns
nonarchimedean local fields `F` and `E` and a ring homomorphism `φ : F →+* E` that is a
closed embedding. Let `B` be a block shape of `m + 1`, `g ∈ GL_{m+1}(F)`, `h` an element of
the block Levi `B.leviSubgroup E` and `d : Fin (m + 1) → Eˣ` with

`h⁻¹ * GeneralLinearGroup.map φ g * h = Iwasawa.diagonalUnits d`.

Suppose the valuations `𝒱(d x)` are equal for coordinates `x`, `z` in the same block and
satisfy `𝒱(d x) < 𝒱(d z)` whenever the block of `x` precedes the block of `z`. Then every
neighborhood `U` of `1` in `GL_{m+1}(F)` contains a compact open subgroup `L` with
`IsIwahoriContraction L (B.unipotentSubgroup F) (B.leviSubgroup F)
(B.oppositeUnipotentSubgroup F) g`. The theorem `splitIwahoriContraction` proves the
statement; `exists_iwahoriContraction_of_conj_diagonal` is the same result with the data
as explicit arguments.

In words: `g` lies in the block Levi over `F`, its blocks are diagonalizable over `E` by a
block-diagonal change of basis, all eigenvalues of one block have the same absolute value,
and the absolute values increase strictly from block to block. Such `g` contracts the block
radical, and Casselman's adapted compact open subgroups exist at `g` over `F`.

The helper lemmas in `Langlands.GeneralLinear.BlockShape` say that for an injective ring
homomorphism `φ`, a matrix `g` lies in the block parabolic, opposite block parabolic, block
radical, opposite block radical or block Levi exactly when `GeneralLinearGroup.map φ g` does
(`map_mem_parabolic_iff`, `map_mem_oppositeParabolic_iff`,
`map_mem_unipotentSubgroup_iff`, `map_mem_oppositeUnipotentSubgroup_iff`,
`map_mem_leviSubgroup_iff`). `mem_leviSubgroup_iff_apply_eq_zero` characterizes the block
Levi by vanishing outside the diagonal blocks.

## Proof

Let `f : GL_{m+1}(F) →* GL_{m+1}(E)` be `x ↦ h⁻¹ φ(x) h`. Mathlib's
`IsClosedEmbedding.generalLinearGroup_map` makes `GeneralLinearGroup.map φ` a closed
embedding, and left and right multiplication are homeomorphisms, so `f` is a closed
embedding. All five membership conditions are entrywise conditions of the form "entry
equals `0`" or "entry equals `0` or `1`", which an injective `φ` detects. Since `h` lies in
the block Levi over `E`, which normalizes both radicals (`leviSubgroup_le_normalizer_unipotentSubgroup`,
`leviSubgroup_le_normalizer_oppositeUnipotentSubgroup`) and is a subgroup, conjugation by
`h` preserves the three subgroups over `E`. Hence the pullbacks under `f` of the block
radical, block Levi and opposite block radical over `E` are the corresponding subgroups over
`F`.

The theorem `iwahoriContractionClosedEmbedding` then applies to `f` with its three
hypotheses:

- uniqueness of ordered factorizations in `GL_{m+1}(E)` is `iwahoriProduct_injective` for
  the whole group;
- the principal congruence subgroup of level `1` over `F` has the ordered decomposition by
  `principalLevelSubgroup_iwahoriProduct_bijective`;
- `f g` is the diagonal matrix `diag(d)`. By `exists_pos_principalLevelOpenSubgroup_subset`
  every neighborhood of `1` over `E` contains a principal congruence subgroup of some positive
  level. That subgroup is compact (`isCompact_principalLevelOpenSubgroup`) and satisfies the
  contraction conditions at `diag(d)` by `diagonalUnits_isIwahoriContraction`.

The conclusion of `iwahoriContractionClosedEmbedding`, rewritten with the three pullback
identities, is the statement.

## Source and provenance

Casselman, *Characters and Jacquet Modules*, Math. Ann. 230 (1977), Lemma 2.1, printed
p. 102, attributes to Deligne the existence of arbitrarily small compact open subgroups with
an Iwahori factorization relative to a parabolic subgroup, stable under the contracting
element in the sense above. This module is the case of `GL_{m+1}` and a standard block
parabolic, for elements diagonalizable over an extension field by a Levi element with
block-ordered eigenvalue sizes, such as a regular semisimple element of the block Levi whose
blocks have eigenvalues of one absolute value each, ordered by that absolute value. The
proof is the one sketched above: descent from principal congruence subgroups over the
extension field through the closed embedding.
