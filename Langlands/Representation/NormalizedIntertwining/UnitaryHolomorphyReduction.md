# Reduction of MW Proposition I.10 to Speh blocks

## Result

`unitaryHolomorphy_of_spehBlock_refinement` proves `UnitaryHolomorphyStatement` (MW
Proposition I.10) from `SpehBlockHolomorphyStatement` (the case of Speh blocks, bound `-1`)
and `RefinementHolomorphyStatement` (passing from refined blocks to the original blocks). It
follows the proof of MW §I.10, printed p. 639: every block is refined into Speh
representations, the exponents of the complementary inductions are moved into the parameter,
and the bound `-ε` for the original parameter becomes the bound `-1` for the refined one.

## Proof

Let `π_j ≅ τ_{j,1} × ⋯ × τ_{j,r_j}` (normalized product over a shape `C_j`) be the given
presentations, each `τ_{j,k}` a Speh representation or a complementary induction.

1. `exists_spehPieces` writes each `τ_{j,k}` as a twisted product
   `twistedProductInduced R ρ w` of Speh representations with exponents `w` satisfying
   `|w| < 1/2` and `ε ≤ 1 - 2|w|`, the pieces being irreducible and admissible:
   - a Speh representation `τ` is the one-block product (`oneBlock`) of itself with
     exponent `0` (`twistedProductInducedZeroIso`, `Classification.oneBlockProductIso`); it
     is irreducible because `IsSpeh` passes along the isomorphism
     (`Classification.SpehDatum.IsSpeh.of_iso`);
   - a complementary induction `ν^α S × ν^{-α} S` is by definition
     (`SpehDatum.complementaryInduced`) the twisted product over `BlockShape.uniform 2` of
     two copies of `S` with exponents `α`, `-α`, and `|±α| = α < 1/2`, `ε ≤ 1 - 2α`.

   Admissibility comes from irreducibility
   (`Classification.TwoFactorCommutativity.isAdmissible_of_isIrreducible`).
2. Induction in stages (`flattenedProductIso`, from `Parabolic.orderedProductRegrouping`
   along the flattening `(C_j).flatten R_j` and its numbering `flattenBlockEquiv`) gives
   `π_j ≅ twistedProductInduced ((C_j).flatten R_j) ρ'_j v'_j`, the flattened Speh pieces with
   their exponents; the twisted blocks of the inner products are, block by block, those of
   the flattened product.
3. `RefinementHolomorphyStatement`, applied to these refinements, reduces the claim for every
   `σ` to holomorphy and nonvanishing of `N(σ', ρ'', ·)` at `s''` for every `σ'`, where
   `ρ''` is the doubly flattened family of Speh pieces and `s''` equals `s_j + v` at a piece
   of `π_j` with exponent `v`.
4. `SpehBlockHolomorphyStatement` gives this once `Re(s''_k - s''_l) > -1` for `k < l`. By
   `flattenBlockEquiv_lt_iff`, `k < l` means that the piece `k` belongs to `π_j` and the
   piece `l` to `π_h` with `j < h`, or both belong to the same `π_j`. In the first case
   `Re(s_j - s_h) > -ε` and `v_k - v_l ≥ -|v_k| - |v_l| ≥ ε - 1`, because
   `ε ≤ 1 - 2|v_k|` and `ε ≤ 1 - 2|v_l|`; in the second case the real parts of `s` cancel and
   `v_k - v_l > -1` since `|v_k|, |v_l| < 1/2`.

## Remarks

- The theorem takes the two statements as hypotheses; it is a reduction and does not prove
  them.
- `flattenedProductIso` and the auxiliary isomorphism `reindexRankIso` follow the private
  lemmas `headPieceFlattenedBlocks_inducedIso` and `headPieceReindexRankIso` of the module
  `Langlands.Representation.Classification.TadicHeadPieceFactorization`.
