# Irreducible heads of products attached to split segments

`SmoothRep.isIrreducibleHead_of_isQuotient` states that a nonzero quotient `Q` of a finite-length smooth representation `P` inherits its irreducible head. Pulling back two irreducible quotient maps along `P ⟶ Q` gives equal
kernels on `P`, and surjectivity makes the original kernels equal on `Q`.

For a segment split at an interior position, let `LI` and `LT` denote the heads of its initial and terminal subsegments and let `ω` be the compatible central character.
`KPSegment.isIrreducibleHead_initialSplit_of_isKPSegmentHead` gives the
irreducible head \(L\) of the normalized induction of a metaplectic tensor
product for `ω` of `LI` and `LT`. The quotient clause of
`KPProductAssociativityFor.pair` and `SmoothRep.IsQuotient.trans_iso` make this
induction a quotient of `Π(Δ)_ω`. The head descends to it by
`SmoothRep.isIrreducibleHead_of_isQuotient`.
