# Inserting an index into a strictly increasing tuple

This module supplies the combinatorics of the Čech homotopy that removes one member `U k` of a
cover (module `CechRetractionHomotopy`). Čech cochains in the module `LocalCechExactness` are
indexed by strictly increasing tuples `σ : Fin (q + 1) ↪o ι` in a linearly ordered type `ι`, with
faces `cechFace σ j` (delete the `j`-th entry). Given left inverses
`R_τ : P(U_τ ∩ U k) → P(U_τ)` of restriction (`CechRestrictionRetraction`), the homotopy operator
sends a cochain `c` to `(Hc)(τ) = (-1)ᵖ R_τ(c(τ ∪ {k}))` for tuples `τ` not containing `k`, where
`p` is the position of `k` in `τ ∪ {k}`; note that `c(τ ∪ {k})` is a section over
`U_τ ∩ U k`, and `R_τ` carries it to `U_τ`. So one needs the tuple `τ ∪ {k}` and the position of
`k` in it.

The declarations live in `Langlands.Cohomology.ArtinComparison`.

## Definitions

- `cechPos k τ : Fin (q + 2)` is the number of entries of `τ` below `k`; `lt_cechPos_iff`:
  `t < cechPos k τ ↔ τ t < k`, and `cechPos_val_eq` characterizes it by this property (any
  `m ≤ q + 1` with `t < m ↔ τ t < k` for all `t` equals `cechPos k τ`).
- `cechInsert k τ hk : Fin (q + 2) ↪o ι`, for `k` not among the entries of `τ`, is
  `Fin.insertNth (cechPos k τ) k τ`, strictly increasing by `strictMono_insertNth_cechPos`.

## Results

- `cechInsert_apply_cechPos`, `cechInsert_apply_succAbove`: the entries of `cechInsert k τ` are
  `k` at position `cechPos k τ` and the entries of `τ` elsewhere.
- `cechFace_cechInsert_cechPos`: deleting `k` again gives `τ`.
- `range_cechFace` (`range (cechFace σ j) = range σ \ {σ j}`), `range_cechInsert`
  (`range (cechInsert k τ) = insert k (range τ)`), `not_mem_range_cechFace`.
- `eq_cechInsert_cechFace`, `cechPos_cechFace`: a tuple `σ` is the insertion of `σ p` into its
  `p`-th face, at position `p`.
- `cechFace_cechInsert_succAbove`: the faces of `cechInsert k σ` away from `k` are the insertions
  of `k` into the faces of `σ`: deleting position `(cechPos k σ).succAbove j` of `cechInsert k σ`
  gives `cechInsert k (cechFace σ j)`.
- `cechPos_cechFace_val`: the position of `k` in `cechFace σ j` is `cechPos k σ - 1` if
  `j < cechPos k σ` and `cechPos k σ` otherwise.
- `neg_one_pow_cechPos_succAbove`: the sign identity
  `(-1)^((cechPos k σ).succAbove j + cechPos k σ) = -(-1)^(j + cechPos k (cechFace σ j))`,
  which makes the terms of `δH + Hδ` away from `k` cancel.

## Provenance

These are the standard index manipulations behind the contracting homotopy `c ↦ c(k, ·)` of the
alternating Čech complex of a cover one of whose members `U k` is the whole space, stated for
tuples indexed by order embeddings.
