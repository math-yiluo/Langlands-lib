# Cancelling the removed segments in the infinitesimal parameters

Module `Langlands.Endoscopy.CoTempered.JacquetLambda`.

Source: Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504), §7.4 "The inductive case (a)".

In case (a) the smaller co-tempered parameter is
`φ₀' = φ₀ − ρ₁ ⊠ (S_{2x+1}^{⊕ m−1} ⊕ S_{2y+1}) ⊕ ρ₁ ⊠ S_{2x−1}^{⊕ m}`, and by Corollary
"Lparameters" of the source the L-parameters of `π₀` and of the smaller representation `π₀'`
are related by
`φ_{π₀} = φ_{π₀'} ⊕ ρ₁(|·|^{(x+y)/2} ⊕ |·|^{−(x+y)/2}) ⊠ S_{y−x+1} ⊕ (ρ₁(|·|^x ⊕ |·|^{−x}) ⊠ S_1)^{⊕ m−1}`.
The source uses that the smaller pair `(ψ₀', π₀')` again satisfies the hypotheses of the
induction. In the Library two of these hypotheses are data of the smaller case: the
agreement of the infinitesimal parameters of `ψ₀'` and `φ_{π₀'}` (`Infinitesimal`,
`Langlands.Endoscopy.CoTempered.JacquetScaling`) and the shape of `φ_{π₀'}` in the common
basis of Weil representatives. This module derives both from the corresponding data of the
original pair: the strings removed from `ψ₀` are exactly the expansions, into blocks of
Deligne length one, of the ordinary segments removed from `φ_{π₀}`, so they cancel.

All theorems take the statements they use as explicit hypotheses:
`SimConjCancelStatement` (`Langlands.Endoscopy.Parameter.SimConjCancel`, cancellation of a
common summand of simultaneously conjugate block sums), `BlockLambdaStatement`
(`Langlands.Endoscopy.Parameter.BlockLambda`, the infinitesimal parameter of a block
`τ |·|^{c/2} ⊠ S_d` is that of its expansion into the blocks
`τ |·|^{expandedExponent c d k / 2} ⊠ S_1`, `k < d`), `InitialWeilMatchStatement`,
`DirectSumLStatement` and `JacquetOrdinaryStatement`.

## Contents

### Expansion of blocks

- `expand t` (definition): for a block label `t = (b, c, l)`, the multiset of the `l` labels
  `(b, expandedExponent c l k, 1)`, `k < l`, of the blocks of Deligne length one in the
  restriction of the block to the Artin norm diagonal (`expandedExponent c l k = c + l − 1 − 2k`,
  `Langlands.Endoscopy.Parameter.BlockLambda`).
- `expand_family`: the expansion of the labels of a finite family `(b i, c i, d i)` is the
  family indexed by `Σ i, Fin (d i)`. Proof: `Multiset.bind_map` and `Multiset.map_bind`,
  then termwise `Multiset.map_map`.

### The infinitesimal parameters

- `lam φ` (abbreviation): the infinitesimal parameter `artinLambda F E φ` as a family of
  matrices on the Weil group.
- `simConj_of_units`: a single invertible matrix intertwining two families of invertible
  matrices gives a simultaneous conjugacy (`SimConj`) of the underlying matrix families.
- `lam_simConj`: a simultaneous conjugacy of the values of `φ` with a family `B` on
  `W_E × SL₂` restricts to one of `lam φ` with `w ↦ B (w, diagonal w)`, by `SimConj.comp`.
- `lambda_cancel`: let `φ` be the block sum (`IsBlockSum`) of `φ'` and `R`, let `χ` have shape
  `Δ' + ΔR.bind expand`, `χ'` shape `Δ'` and `R` shape `ΔR` in a common basis `ρ`
  (`InitialFamilyShape`). If the infinitesimal parameters of `χ` and `φ` are conjugate by one
  invertible matrix at every element of the Weil group, then so are those of `χ'` and `φ'`.
  Proof: the presentations of the shapes are compared by injectivity of `initialLabel`, so
  the presentation of `χ` is that of `χ'` plus the labels of the expansion of `R`;
  `Presents.exists_isBlockSum` (`Langlands.Endoscopy.CoTempered.BlockSplit`) splits `χ` as a
  block sum `χ₁ ⊕ χ₂` with `χ₁` conjugate to `χ'` (`Presents.unique`). The enumerations of
  the expansion of the blocks of `R` and of the blocks of `χ₂` differ by a bijection
  (`exists_equiv_of_map_univ_eq`), which identifies the dimensions and lets
  `BlockLambdaStatement` give a conjugacy of the infinitesimal parameters of `χ₂` and `R`.
  Restricting the block sums to the Artin norm diagonal and composing the conjugacies gives
  `lam χ' ⊕ lam R ∼ lam φ' ⊕ lam R`, and `SimConjCancelStatement` cancels `lam R`.

### The strings of case (a)

- `univ_map_fin`, `strings_single`, `expand_range`: enumerations over `Fin n` rewritten as
  maps over `Multiset.range n`; in particular the strings (`initialStrings`) of one block
  `(b, n)` are `(b, n − 1 − 2i, 1)`, `i < n`.
- `strings_top`: if `n = d + 2 + 2s`, `l = s + 1` and `c = d + 1 + s`, the strings of the block
  `(b, n)` are those of `(b, d)` together with the expansions of the two twisted blocks
  `twists b c l = {(b, c, l), (b, −c, l)}`. Proof: `Multiset.range (s + 1 + d + (s + 1))` is
  split into three ranges and the three pieces are matched with `ring`.
- `strings_replicate`, `bind_nsmul`: strings and `Multiset.bind` commute with `k •` and
  `replicate k`.
- `strings_removedA`: the strings of `removedA ρ (d+2) (d+2+2s) (m+1)` (the `m` blocks of
  length `d + 2` and the block of length `d + 2 + 2s`) are the strings of
  `added ρ (d+2) (m+1)` together with the expansions of
  `pairs ρ (d+2) (m+1) s` (`Langlands.Endoscopy.CoTempered.JacquetSegments`). Proof:
  `strings_top` with `s = 0` for each short block and with `s` for the long block.
- `strings_residualA`: for `2 ≤ d ≤ t`, `t ≡ d (mod 2)`, `0 < m` and
  `removedA ρ d t m ≤ φ`,
  `initialStrings φ = initialStrings (residualA φ ρ d t m) + (pairs ρ d m ((t − d)/2)).bind expand`.
  Proof: write `d = d' + 2`, `t = d' + 2 + 2s`, `m = m' + 1`, unfold
  `residualA φ ρ d t m = φ − removedA ρ d t m + added ρ d m`, and apply `strings_removedA`.
  This is the multiset form of the identity of strings behind the relation between `ψ₀` and
  `ψ₀'` above: `ρ₁ ⊠ S_1 ⊠ S_{2x+1}` contributes the strings of `ρ₁ ⊠ S_1 ⊠ S_{2x−1}` and of
  `ρ₁|·|^{±x}`, and `ρ₁ ⊠ S_1 ⊠ S_{2y+1}` those of `ρ₁ ⊠ S_1 ⊠ S_{2x−1}` and of
  `ρ₁|·|^{±(x+y)/2} ⊠ S_{y−x+1}`.

### The two derived hypotheses of case (a)

- `infinitesimalA`: for a case `c`, a chain `C`, a rank change `A : JacquetRank c.T q`, a source
  `Q : StarSource (A.inducing cat) S o'` and a basis `basis : JacquetBasisA c C δ`
  (`Langlands.Endoscopy.CoTempered.JacquetChoiceA`), assume
  - `parts`: the original ordinary multisegment `c.mark.hnt.m₀` is `Q.m₀` plus
    `removed δ C.d C.m ((C.t − C.d)/2)`;
  - `same`: the Weil representatives of `Q` and of the original ordinary parameter agree on
    the segments of `Q.m₀`;
  - `temp`: the tempered pieces of the two ordinary parameters are conjugate;
  - `arthur`: the Arthur parameter `A.ψ₀` of the smaller case has the shape
    `initialStrings (residualA c.X.φ₀ C.ρ C.d C.t C.m)` in the basis `basis.ρ`.

  Then `Infinitesimal A.factors`. Proof: `JacquetOrdinary.OnLine.split`
  (`Langlands.Endoscopy.CoTempered.JacquetWeil`) applied to `basis.line` splits the original
  ordinary parameter as the block sum of the smaller one and a summand of shape
  `pairs C.ρ C.d C.m ((C.t − C.d)/2)`; `strings_residualA` rewrites the shape `basis.arthur`
  of the original Arthur parameter; and `lambda_cancel` applied to `basis.infinitesimal`
  gives the conclusion.
- `standardA`: with `Q`, `same` and `temp` as above and `sub : Q.m₀ ≤ c.mark.hnt.m₀`, let the
  tempered piece of the original ordinary parameter have shape `Δt` in a basis `ρ`, and let
  `lab` and `dlab` label blocks conjugate to the ordinary piece of each segment of `Q.m₀` and
  to its conjugate dual. Then the ordinary parameter `A.φπ₀` of the smaller case has the
  shape `Δt + (Q.m₀.map lab + Q.m₀.map dlab).map initialLabel` in `ρ`. Proof: the first part
  of `JacquetOrdinaryStatement` realizes `A.φπ₀` by a tempered piece conjugate to the
  original one together with the pairs of the segments of `Q.m₀`; the original tempered
  piece realizes itself (`Presents.single`); `Realizes.presents_add`
  (`Langlands.Endoscopy.CoTempered.StandardBlockSum`) presents `A.φπ₀` by the presentation of
  `Δt` together with `Q.m₀.map lab + Q.m₀.map dlab`, and `initialFamilyShape_iff_presents`
  turns the presentation into a shape.
