# Complex twists of real block lists

Module `Langlands.Global.Factors.RealTwoBlockJacquetTwist`, namespace
`Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock`. It states no `Prop`-valued
statement.

## Contents

- `twistBlockC s`: twist of a real block by `|·|^s` for a complex `s`. A character block keeps its
  parity and an induction block keeps its weight; the exponent increases by `s`.
  `twistC s ds = ds.map (twistBlockC s)`.
- `rank_twistBlockC`, `realRank_twistC`: twisting preserves ranks.
- `realInducedBlockAt_twistC`: the induction blocks of a twisted list are the twisted induction
  blocks, of the same weights.
- `expand_twistC`: expansion (`RealPrincipalSeries.expand`) commutes with twisting.
- `map_twistBlockC_characterList`: twisting `characterList p z` shifts every exponent by `s`.
- `characterList_append`: `characterList p₁ z₁ ++ characterList p₂ z₂` is
  `characterList (blockCat p₁ p₂) (blockCat z₁ z₂)`.

The content is internal to the formalization of the local two-block Jacquet integral.
