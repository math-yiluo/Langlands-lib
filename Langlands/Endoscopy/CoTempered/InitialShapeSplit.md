# The parameter decompositions of the inductive case (b)

Module `Langlands.Endoscopy.CoTempered.InitialShapeSplit`.

Source: Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504), §7.5 "The inductive case (b)", p. 132, and
Corollary C.5.2.

In the inductive case (b), `ψ₀` contains `ρ₁ ⊠ S₁ ⊠ S_{2x+1}` with multiplicity `m`, and
`ψ₀'` is obtained by replacing `m − 1` of these summands by `ρ₁ ⊠ S₁ ⊠ S_{2x−1}`. The
multiplicativity of γ-factors is applied to the decompositions

- `φ_{ψ₀} = K ⊕ Pup` and `φ_{ψ₀'} = K ⊕ Plow`, where `Pup` and `Plow` are the L-parameters of
  `(ρ₁ ⊠ S₁ ⊠ S_{2x+1})^{⊕ m−1}` and `(ρ₁ ⊠ S₁ ⊠ S_{2x−1})^{⊕ m−1}`, and `K` is the common rest;
- `Pup = Plow ⊕ Q`, with `Q = (ρ₁(|·|^x ⊕ |·|^{−x}) ⊠ S₁)^{⊕ m−1}`, since the diagonal
  restriction of `S_{2x+1}` is `|·|^x ⊕ S_{2x−1}|_{diag} ⊕ |·|^{−x}`;
- `φ_{π₀} = φ_{π₀'} ⊕ Q` (Corollary C.5.2).

This module derives these four block sums from block descriptions of the parameters. The
structure `StarChangeB` (`Langlands.Endoscopy.CoTempered.StarPacketB`) records them.

## Shapes

`InitialFamilyShape F E χ ρ Δ` (`Langlands.Endoscopy.CoTempered.InitialTensor`) says that the
L-parameter `χ` is conjugate to the direct sum of the blocks `ρ_b |·|^{c/2} ⊠ S_d`, with
`(b, c, d)` running through the multiset `Δ`. The module `InitialFamilyPresents` identifies
this with the presentation `Presents` by the blocks `shapeBlock F E ρ`, with labels in
`W × ℤ × ℕ+` mapped to `W × ℤ × ℕ` by `initialLabel`
(`initialFamilyShape_iff_presents`, `InitialFamilyShape.exists_presents`).

- `InitialFamilyShape.split`: if `χ` has shape `Δ₁ + Δ₂` on the base `ρ`, there are
  L-parameters `χ₁`, `χ₂` with `IsBlockSum χ χ₁ χ₂`, `χ₁` of shape `Δ₁` and `χ₂` of shape `Δ₂`,
  both on the base `ρ`. Proof: write the shape as a presentation by `N` with
  `N.map initialLabel = Δ₁ + Δ₂`, lift `Δ₁` and `Δ₂` back to labels in `W × ℤ × ℕ+` (every label
  of `Δ₁ + Δ₂` has positive Deligne length), so that `N` is the sum of the two lifts by the
  injectivity of `initialLabel`. Then apply `Presents.exists_isBlockSum`
  (`Langlands.Endoscopy.CoTempered.BlockSplit`) and turn the two presentations back into shapes.
- `InitialFamilyShape.simConj`: if `χ` has shape `Δ` on the base `ρ`, `χ'` has the same shape
  `Δ` on the base `ρ'`, and `weilValues (ρ b)` and `weilValues (ρ' b)` are simultaneously
  conjugate for every label `(b, c, d) ∈ Δ`, then `χ` and `χ'` are simultaneously conjugate.
  Proof: both presentations use the same multiset of labels, by the injectivity of
  `initialLabel`. Each block of `ρ` is conjugate to the block of `ρ'` with the same label
  (`blockEntry_simConj`), so `Presents.map_of_mem` moves the presentation of `χ` to the blocks
  of `ρ'`. `Presents.unique` then compares it with the presentation of `χ'`.

## Strings

`initialStrings φ` (`Langlands.Endoscopy.CoTempered.InitialTensor`) replaces each `(b, d) ∈ φ`
by the `d` labels `(b, d − 1 − 2i, 1)`, `0 ≤ i < d`. These are the blocks of the diagonal
restriction of `S_d`, with twists written doubled.

- `initialStrings_add`: `initialStrings (φ + ψ) = initialStrings φ + initialStrings ψ`.
- `mem_initialStrings`: for every label `z ∈ initialStrings φ` there is `a` with
  `(z.1, a) ∈ φ`.
- `initialStrings_lower`: the strings of `(b, d + 2)` are those of `(b, d)` together with
  `(b, d + 1, 1)` and `(b, −(d + 1), 1)`.
- `initialStrings_replicate_lower`: the same for `k` copies:
  `initialStrings (k · (b, d + 2)) = initialStrings (k · (b, d)) + k · (b, d + 1, 1) +
  k · (b, −(d + 1), 1)`.
- `initialStrings_added`: the strings of `JacquetBlocks.added b (d + 2) k` (which is
  `k · (b, d)` when `d > 0` and empty when `d = 0`) are those of `k · (b, d)`. When `d = 0`, both
  sides are empty.

## `exists_changeB_splits`

Let `φ₀ : Multiset (W × ℕ)`, `l : W`, `2 ≤ d` and `μ − 1 ≤ count (l, d) φ₀`. Let
`residualB φ₀ l d μ` (`Langlands.Endoscopy.CoTempered.JacquetBlocks`) be `φ₀` with `μ − 1`
copies of `(l, d)` replaced by the multiset `added l d (μ − 1)`. Assume:

- `χ` has shape `initialStrings φ₀` on a base `ρ`;
- `χ'` has shape `initialStrings (residualB φ₀ l d μ)` on a base `ρ'`;
- for every `(b, a) ∈ residualB φ₀ l d μ`, `weilValues (ρ b)` and `weilValues (ρ' b)` are
  simultaneously conjugate;
- `IsBlockSum φπ φπ' Q` for every `Q` of shape
  `(μ − 1) · (l, d − 1, 1) + (μ − 1) · (l, 1 − d, 1)` on the base `ρ`. This is the form in which
  Corollary C.5.2 enters; with `d = 2x + 1` this shape is
  `(ρ_l(|·|^x ⊕ |·|^{−x}) ⊠ S₁)^{⊕ μ−1}`.

Then there are L-parameters `K`, `Pup`, `Plow`, `Q` with `IsBlockSum χ K Pup`,
`IsBlockSum χ' K Plow`, `IsBlockSum Pup Plow Q` and `IsBlockSum φπ φπ' Q`.

Proof: write `d = d' + 2` and `φ₀ = R + (μ − 1) · (l, d' + 2)`. By the string lemmas, the shape
of `χ` is `initialStrings R + (initialStrings (added l (d' + 2) (μ − 1)) + the end labels)`,
and the shape of `χ'` is `initialStrings R + initialStrings (added l (d' + 2) (μ − 1))`.
Splitting the shape of `χ` twice gives `K` (shape `initialStrings R`), `Pup`, `Plow` (shape the
strings of `added`) and `Q` (shape the end labels `(μ − 1) · (l, d' + 1, 1) + (μ − 1) ·
(l, −(d' + 1), 1)`), with `χ = K ⊕ Pup` and `Pup = Plow ⊕ Q`. Splitting the shape of `χ'` gives
`χ' = K' ⊕ Plow'` with the same two shapes on the base `ρ'`. `InitialFamilyShape.simConj` shows
that `K' ≅ K` and `Plow' ≅ Plow`, so `χ' = K ⊕ Plow` (`IsBlockSum.congr`). The last block sum is
the hypothesis applied to `Q`, whose end labels equal `(l, d − 1, 1)` and `(l, 1 − d, 1)`.

## `StarChangeB.nonempty_of_shapes`

For `X Y : StarData` with `Y.factors` equal to `X.factors` except that `n`, `ψ₀`, `φπ₀` are
replaced by `n'`, `ψ₀'`, `φπ₀'`, the hypotheses of `exists_changeB_splits` with
`χ = associatedArtinRep X.factors.ψ₀`, `χ' = associatedArtinRep ψ₀'`, `φπ = X.factors.φπ₀` and
`φπ' = φπ₀'` give `Nonempty (StarChangeB X Y)`. The structure is built from the four block sums.

## `StarChangeB.ofShapes`

Under the same hypotheses, the noncomputable definition `StarChangeB.ofShapes` is a term of
`StarChangeB X Y`, chosen by `Classical.choice` from `StarChangeB.nonempty_of_shapes`. It is the
form required by the field `StarLiftB.change` (`Langlands.Endoscopy.CoTempered.StarPacketB`).
