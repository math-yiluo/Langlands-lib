# Proof that the inducing character term is a class function on `MA`, split rank at most one

`Langlands.RealReductive.inducingCharacterTermInvarianceRankOne.{u,v,w} R` proves
`InducingCharacterTermInvarianceRankOneStatement.{u,v,w} R` (module
`InducingCharacterTermInvarianceRankOneStatement`) for every real reductive group `R`.

That statement is `R.HasSplitRankAtMostOne → InducingCharacterTermInvarianceStatement R`. The
conclusion holds without the hypothesis: `inducingCharacterTermInvariance` (module
`InducingCharacterTermInvarianceProof`) proves `InducingCharacterTermInvarianceStatement R` for
every `R`, and the proof here discards the split-rank hypothesis and applies it.
