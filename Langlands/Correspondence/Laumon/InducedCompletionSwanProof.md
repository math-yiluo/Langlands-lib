# Swan conductors of an induced representation at a closed point of a curve

`Langlands.Henniart.Laumon.inducedCompletionSwan` proves
`InducedCompletionSwanStatement.{u, v}`, with `u` the universe of the curves and `v` the
universe of the representation carrier. [Statement](InducedCompletionSwan.md)

The proof applies `inducedCompletionSwanReduction` to five theorems.
[Reduction](InducedCompletionSwanReduction.md)

- `ladicSwanInduction` gives the Swan conductor of each local
  induction from the residue degree, the ramification index and the different exponent.
  [Local induction](LadicSwanInductionProof.md)
- `inducedRestrictionSwan` gives the Swan conductor of the
  restriction of the global induction as the sum over the Mackey double cosets.
  [Mackey formula](InducedRestrictionSwanProof.md)
- `coverPlaceDoubleCoset` chooses representatives indexed by the points `y` above `x` and
  matches the valuation rings of the transported places to those of the completion choices at `y`.
  [Place comparison](CoverPlaceDoubleCosetProof.md)
- `coverCompletionInvariants` identifies the local ramification index with `e_y` and the
  different ideal with the `δ_y`-th power of the maximal ideal. It also gives
  `f(E_y/F) · deg x = deg y`, where `F` and `E_y` are the completions at `x` and `y`.
  [Completion invariants](CoverCompletionInvariantsProof.md)
- `coverCompletionSwan` identifies the local Swan conductor over `E_y` with the conductor
  computed using the completion choice at `y`. [Swan comparison](CoverCompletionSwanProof.md)

The reduction thus rewrites the term for `y`, after multiplication by `deg x`, as
`deg y · (sw_y(A) + (δ_y + 1 − e_y) · dim A)`. This yields the stated fibre
sum for the conductor of the induced representation.
