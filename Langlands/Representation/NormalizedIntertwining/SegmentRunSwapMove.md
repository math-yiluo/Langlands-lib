# Affine item centres and the refined swap

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunSwapMove`.

The centres of the items of an arrangement and the refined parameters built from them are
affine families on the parameter space `ℂ^m` of the segments, with integral linear part. A
presentation can therefore be pulled back along them (`RationalFamily.affineRestrict`, module
`AffineRestriction`) as soon as it is regular at some point of their image. For the refined
exchange of two items of different segments, `exists_holomorphic_refinedSwap` supplies such a
point: the normalized operator of the exchange is holomorphic there, that is, some normalized
presentation is regular there. The module also records the comparison of normalized operators
on subblocks for restrictions of full presentations.

## Declarations

- `arrCentreConst`, `arrCentreCoeff`, `arrCentre_affine`: the item centres are
  `arrCentreConst g + ∑ i, arrCentreCoeff g i · t i`.
- `refinedParameter_arrCentre_affine`, `refinedParameter_affine`: the refined parameter of the
  item centres and the real offsets is affine in the segment parameters.
- `swap_get_left`, `swap_get_right`: the items at the two exchanged positions.
- `exists_holomorphic_refinedSwap`: for blocks that are irreducible, admissible and
  square-integrable, and items `x`, `x'` of different segments, the normalized operator of the
  refined exchange is holomorphic at the refined parameter of the item centres at some point
  `t* ∈ ℂ^m`. Proof: take `t*` equal to the real number `R` at the segment of `x` and `0`
  elsewhere, where `R` is one plus the sum of the absolute values of the real parts of all
  constant gaps. Every inversion of the refined exchange pairs a member of `x` with a member of
  `x'`, and its real gap is at least `R` minus that sum, that is at least `1`, hence positive.
  Square-integrable blocks are tempered, and `temperedStrictHolomorphy` applies.
- `refinedSubblock_cleared_eq_of_full`: the comparison of normalized operators on subblocks
  (`refinedSubblock_cleared_eq_of_pairs`, module `SubblockNormalizedComparison`) for the
  restriction of a full presentation `P₀` along the refined parameters. The hypothesis that
  `P₀` is regular at the refined parameter of some point `s₀` is what makes the affine
  restriction of `P₀` exist.
