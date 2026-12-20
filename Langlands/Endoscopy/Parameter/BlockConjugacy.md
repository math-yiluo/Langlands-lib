# Simultaneous conjugacy of matrix families and block presentations

Module `Langlands.Endoscopy.Parameter.BlockConjugacy`.

Local L-parameters of `GL_N` are handled in the Library as concrete
homomorphisms into `GL_N(ℂ)`, and their decompositions into direct sums are
recorded by matrices: `IsBlockSum φ φ₁ φ₂` (module `Parameter.BlockSum`) asks for
one change of basis putting every value of `φ` into block-diagonal form with
blocks the values of `φ₁` and `φ₂`. Standard-module computations instead present
a parameter as a direct sum of pieces indexed by a multiset (segments, a tempered
part and their duals) in no fixed order. This module is the linear algebra
connecting the two descriptions. All of it is elementary: simultaneous
conjugacy of families of square matrices, block-diagonal sums, and the fact that
a direct sum of blocks is determined up to conjugacy by the multiset of its
blocks.

## Simultaneous conjugacy

For families `A : X → Matrix m m ℂ` and `B : X → Matrix n n ℂ` of square complex
matrices indexed by the same set `X`,

```
SimConj A B  :⇔  ∃ e : n ≃ m, ∃ P ∈ GL(m, ℂ), ∀ t, P · A(t) = (B(t) read through e) · P.
```

Here "read through `e`" is `Matrix.reindex e e`, so `SimConj A B` says that
`A(t) ↦ P A(t) P⁻¹` identifies the whole family `A` with `B` after renaming the
indices; the index types may differ. For L-parameters (`X` the source group of
the parameter) this is isomorphism of the underlying representations.

Proved properties:

* `SimConj.refl`, `SimConj.symm`, `SimConj.trans`: an equivalence relation
  (across index types).
* `SimConj.card_eq`: the index types have the same size (the degree).
* `SimConj.trace_eq`: the traces agree at every `t` (equality of characters).
* `SimConj.of_reindex`: a family is conjugate to its reindexing.
* `SimConj.exists_units`: on a common index type, the reindexing can be absorbed
  into the conjugating matrix, by the permutation matrix `permUnits e`
  (`permUnits_mul`: conjugation by `permUnits e` is reindexing along `e`).
* `SimConj.fromBlocks`: conjugacies of two pairs of families give a conjugacy of
  the two-block sums `fromBlocks A₁ 0 0 A₂` and `fromBlocks B₁ 0 0 B₂`;
  `SimConj.fromBlocks_comm`: the two blocks may be exchanged.
* `SimConj.blockDiagonal'`: blockwise conjugacies give a conjugacy of the
  block-diagonal sums `Matrix.blockDiagonal'`.
* `SimConj.blockDiagonal'_comp`: permuting the blocks by a bijection `σ` of the
  index sets does not change the conjugacy class.
* `SimConj.blockDiagonal'_sum`: a block-diagonal sum over `ι ⊕ ι'` is conjugate to
  the two-block sum of the partial sums over `ι` and `ι'`.
* `SimConj.blockDiagonal'_unique`: a block-diagonal sum with one block is that
  block.
* `SimConj.of_isEmpty`: any two families on empty index types are conjugate
  (degree zero).

The auxiliary invertible matrices are `reindexUnits`, `permUnits`,
`fromBlocksUnits` and `blockDiagonalUnits`.

## Presentations by a multiset of blocks

Fix a type `L` of labels, a size `κ l` for each label and a family of blocks
`B l : X → Matrix (κ l) (κ l) ℂ`. For a multiset `M` of labels,

```
Presents κ B A M  :⇔  ∃ r, ∃ v : Fin r → L, {v 0, …, v (r-1)} = M as multisets
                      ∧ SimConj A (t ↦ blockDiagonal'(B (v 0) t, …, B (v (r-1)) t)).
```

So `A` is conjugate to the direct sum of the blocks `B l`, `l` running through
`M` with multiplicity, in some order. The predicate
`Langlands.Endoscopy.CoTempered.StandardParameter.Realizes` of the module
`CoTempered.StandardParameter` has exactly this shape, with labels the pieces
`⟨n, φ⟩` (an L-parameter with its degree) and blocks their values.

Proved properties:

* `exists_equiv_of_map_univ_eq`: two enumerations of the same multiset differ by
  a bijection of the index types. (The same statement is
  `Langlands.LocalFactor.exists_equiv_of_map_univ_eq` in
  `Correspondence.CharacterSumConverse`; it is proved again here to keep the
  imports of this module elementary.) `map_univ_sum`: enumerating over a sum of
  index types adds the multisets.
* `Presents.of_fintype`: an enumeration by any finite index type may be used.
* `Presents.congr`: presentations transfer along `SimConj`.
* `Presents.unique`: two families presented by the same multiset are
  simultaneously conjugate. This is where the order of the blocks is shown not
  to matter.
* `Presents.single`, `Presents.add`: a block presents itself, and two-block sums
  are presented by the sum of the multisets.
* `Presents.zero`, `Presents.isEmpty`: the empty multiset presents exactly the
  families on an empty index type. This covers the degree-zero boundary, where
  a summand is the zero-dimensional parameter.
* `Presents.card_eq`: the size of the index type is the sum of the sizes
  `κ l` over `M` (degree count).
* `Presents.trace_eq`: `trace (A t)` is the sum over `M` of the traces of the
  blocks (character identity).
* `Presents.map`: a presentation in one family of blocks becomes one in another
  family along a map of labels `f` for which each `B l` is conjugate to `B' (f l)`.
* **`Presents.blockSum`**: if `A` is presented by `M₁ + M₂`, `A₁` by `M₁` and `A₂`
  by `M₂`, then `A` is simultaneously conjugate to the block sum
  `fromBlocks (A₁ t) 0 0 (A₂ t)`.

## L-parameters

For local L-parameters `φ : LRep k W N`, `φ₁ : LRep k W N₁`, `φ₂ : LRep k W N₂`:

* `isBlockSum_iff_simConj`: `IsBlockSum φ φ₁ φ₂` holds exactly when the values of
  `φ` are simultaneously conjugate to the block sums of the values of `φ₁` and
  `φ₂`. Combined with `Presents.blockSum`, multiset decompositions of standard
  data give `IsBlockSum`.
* `IsBlockSum.congr`: each summand may be replaced by a parameter whose values
  are simultaneously conjugate to its values.
* `IsBlockSum.comm`: the summands may be exchanged.
* `lClassOf_eq_iff_simConj`: two parameters of the same degree have the same
  L-parameter class `lClassOf` (the quotient by `GL_N(ℂ)`-conjugacy of
  `Parameter.LocalGL`) exactly when their values are simultaneously conjugate.
* `IsBlockSum.of_lClassOf_eq`: `IsBlockSum` depends only on the L-parameter
  classes of the three parameters.
