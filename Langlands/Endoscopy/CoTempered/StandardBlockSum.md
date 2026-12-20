# Block sums of ordinary parameters from standard data

Module `Langlands.Endoscopy.CoTempered.StandardBlockSum`.

Source: H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez and S. W. Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Appendix C.5, Proposition C.5.1 and Corollary C.5.2
(printed pp. 177–178).

## The mathematics

Let `ρ` be a conjugate-self-dual cuspidal representation of `GL_d(E)` and `π` an
irreducible representation of a classical group with standard module
`I(m) ⋊ τ`. Take the maximal `x > 0` with `D_{ρ|·|^{-x}}(π) ≠ 0` and the longest
string of highest derivatives

```
π' = D^{(k_y)}_{ρ|·|^{-y}} ∘ ⋯ ∘ D^{(k_x)}_{ρ|·|^{-x}} (π),   k_x, …, k_y ≥ 1,
```

with standard module `I(m') ⋊ τ'`. Proposition C.5.1 says that
`k_x ≥ k_{x+1} ≥ ⋯ ≥ k_y`, `τ ≅ τ'` and

```
m = m' + Σ_{z=x}^{y} (k_z − k_{z+1}) [x, z]_ρ,   k_{y+1} = 0.
```

Corollary C.5.2 is the consequence for L-parameters:

```
φ_π = φ_{π'} ⊕ ⨁_{z=x}^{y} ( ρ(|·|^{(x+z)/2} ⊕ |·|^{-(x+z)/2}) ⊠ S_{z−x+1} )^{⊕ (k_z − k_{z+1})}.
```

The deduction uses only that the L-parameter of a representation with standard
module `I(m) ⋊ τ` is the parameter of `τ` plus, for each segment of `m`, the
parameter of the segment and its conjugate dual. In this module that input is a
hypothesis, in the form of the predicate `StandardParameter.Realizes` of the module
`CoTempered.StandardParameter`; the multiset part of Proposition C.5.1 is the
structure `ECR.NegativeStringResult` of the module `ECR.NegativeString`, whose index
`i` stands for the exponent `x + i`, so that `seg i = [x, x+i]_ρ` and `k i = k_{x+i}`.
The module turns the two into the block-sum statement `IsBlockSum φ φ' Q` of the
module `Parameter.BlockSum`, with all equalities of parameters up to simultaneous
conjugacy (`Parameter.SimConj`, module `Parameter.BlockConjugacy`).

## Conventions

* `Piece F E` is an L-parameter together with its degree; `pieceValue x` is its
  family of values as matrices. `Realizes φ M` says that `φ` is simultaneously
  conjugate to the direct sum of the pieces of the multiset `M`
  (`realizes_iff_presents`: this is `Parameter.Presents` for the family
  `pieceValue`).
* `paired c M = M + M.map (reflect c)` adds the conjugate duals (ordinary duals in
  the split case `c = none`).
* `P : Δ → Piece F E` gives the parameter of each segment; in Corollary C.5.2,
  `P [x, z]_ρ = ρ|·|^{(x+z)/2} ⊠ S_{z−x+1}`, and the conjugate dual of this piece is
  `ρ|·|^{-(x+z)/2} ⊠ S_{z−x+1}` because `ρ` is conjugate-self-dual. These
  identifications are not used in the proofs, which hold for any `P`.

## Results

General facts in the namespace `Langlands.Endoscopy.Parameter`:

* `IsBlockSum.degree_eq`: in `IsBlockSum φ φ₁ φ₂` the degrees add up.
* `IsBlockSum.self_zero`: `φ` is the block sum of itself and any parameter of degree
  zero.
* `exists_fin_enum`, `Presents.exists_blockDiagonal`: every multiset has an
  enumeration and presents the block-diagonal sum over it.
* `Presents.cons_congr`: one block of a presentation may be replaced by a
  conjugate block.
* `Presents.map_of_mem`: for a multiset `R.map g`, the family of blocks may be
  changed to `B'` along `f` when `B (g l)` is conjugate to `B' (f l)` for each
  `l ∈ R`.
* `Presents.transfer`: if `A` is presented by `M₁ + R.map g` and `A₁` by `M₁` in the
  family `B`, and `A₁` is presented by `N₁` in a family `B'`, then blockwise
  conjugacies `B (g l) ~ B' (f l)` for `l ∈ R` give a presentation of `A` by
  `N₁ + R.map f` in the family `B'`.

In the namespace `Langlands.Endoscopy.CoTempered.StandardParameter`:

* `pieceValue_simConj`: pieces with equal L-parameter classes have conjugate values.
* `paired_add`, `paired_zero`, `degree_paired` (the degree of `paired c M` is twice
  that of `M`), `Realizes.degree_eq` (the degree of a realized parameter is the
  total degree of the pieces) and `Realizes.character_eq` (its character is the sum
  of the characters of the pieces).
* `Realizes.isBlockSum`: if `φ` is realized by `x ::ₘ paired c M`, `φ'` by
  `x' ::ₘ paired c M'` with `x` and `x'` conjugate, `M = M' + R`, and `Q` by
  `paired c R`, then `IsBlockSum φ φ' Q`.
* `Realizes.isBlockSum_of_add`: the same from realizations by `M₁ + M₂`, `M₁` and
  `M₂`; this form imposes no shape on the common part, so it covers a smaller
  parameter of degree zero (realized by the empty multiset, `realizes_zero`).
* `Realizes.isBlockSum_zero`: the case of an empty added term (`M' = M`), with `Q` of
  degree zero.
* `exists_realizes`: assuming the statement `Parameter.DirectSumLStatement`
  (finite block-diagonal sums of L-parameters are L-parameters), every multiset of
  pieces is realized by some L-parameter. This file does not prove that statement.
* `Realizes.presents_add`: if moreover `φ'` is presented in another family of
  blocks `B'` by `N'`, and each removed segment `s ∈ R` and its conjugate dual are
  conjugate to the blocks `B' (lab s)` and `B' (dlab s)`, then `φ` is presented in
  `B'` by `N' + R.map lab + R.map dlab`.

Corollary C.5.2 (section `NegativeString`, `H : ECR.NegativeStringResult seg s k m m' τ τ'`):

* `isBlockSum_of_negativeString`: for tails that are pieces, realizations of `φ` by
  `τ ::ₘ paired c (m.map P)`, of `φ'` by `τ' ::ₘ paired c (m'.map P)` and of `Q` by
  `paired c ((negativeSegments seg s k).map P)` give `IsBlockSum φ φ' Q`. The tails
  agree by `H.tail` and the multisets by `H.segments`.
* `isBlockSum_of_negativeString_lClass`: the same when the tails are L-parameter
  classes `τ = lClassOf t`, `τ' = lClassOf t'` and `φ`, `φ'` are realized with the
  representatives `t`, `t'`.
* `presents_of_negativeString`: the presentation form `Realizes.presents_add` with
  `R = negativeSegments seg s k`.
* `degree_of_negativeString`: `deg φ = deg φ' + 2 · (degree of the removed
  segments)`, so the degree strictly drops when a removed segment has positive
  degree.
* `isBlockSum_single`: the pattern with a single derivative (`s = 0`): `Q` is
  realized by `k 0` copies of the piece of `seg 0 = [x, x]_ρ` and their conjugate
  duals.
* `isBlockSum_one_after_first`: the pattern `k i = 1` for `0 < i ≤ s`: `Q` is
  realized by `k 0 − 1` copies of the piece of `seg 0`, one copy of the piece of the
  long segment `seg s = [x, x+s]_ρ`, and their conjugate duals. For `s = 0` the long
  segment is `seg 0` itself, and the count is `k 0` copies of `seg 0` in total.

In the last two statements the tails are any pieces `x`, `x'` with conjugate values,
and the tail type `T` of `H` is arbitrary.
