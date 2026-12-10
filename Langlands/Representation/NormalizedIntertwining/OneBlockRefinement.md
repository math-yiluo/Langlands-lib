# Every block as its own one-block refinement

Module `Langlands.Representation.NormalizedIntertwining.OneBlockRefinement`.

A normalized product induced from a single block is that block. This lets any family of blocks
`π i` of `GL_{n i + 1}` be written in the refined form `π i ≅ δ_{i,1}[v_{i,1}] × ⋯` used by the
Library's analysis of segment diagrams along refinements (module `GenericSegmentDiagramInputsProof`;
the refined shape `literalRefinementShape` is defined in `GenericSegmentRangeKeys`), with one factor `δ_{i,1} = π i` and exponent `v_{i,1} = 0`.

## Declarations

- `oneBlock_sum`: the one-factor sizes add up, `∑ l : Fin 1, (n i + 1) = n i + 1`; this is the
  size condition of `literalRefinementShape n (fun _ => 1) (fun i _ => n i)`.
- `nonempty_oneBlockIso`: for a block shape `C` with one block, the normalized product
  `((normalizedProductInductionFunctor C).obj A)` is isomorphic to the block `A i`, transported
  along the equality of ranks by `Derivative.generalLinearRankCast`. Proof:
  `singleBlockNormalizedProductEquiv` (module `Langlands.Representation.Induction.SingleBlock`)
  followed by `Classification.SegmentProductOrderedAssembly.rankCastEquiv`.
- `nonempty_iso_oneBlock`: every `π i` is isomorphic to `twistedProductInduced` of the one-block
  shape `literalRefinementShape n (fun _ => 1) (fun i _ => n i) (oneBlock_sum n) i` with the single
  block `π i` and exponent `0`. Proof: `twistedProductInducedZeroIso` (module
  `Classification.SupercuspidalInductionTransports`) and `nonempty_oneBlockIso`.
- `oneBlock_offsets`: the zero exponents satisfy `|0| < 1/2` and `1 ≤ 1 − 2 |0|`, the exponent
  conditions of the refined data with `ε = 1`.
