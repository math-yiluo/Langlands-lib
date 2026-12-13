# Derivatives of a special head

Let $\Delta$ have length $m$ and cuspidal rank $r$, and let $\pi$ be a supplied irreducible head of its increasing induction. For a fixed unitary additive character, `HeadDerivative.top_line` proves that the derivative of order $mr$ has complex dimension one. `HeadDerivative.single` proves finite length at every order $0\leq k\leq mr$. Each irreducible subquotient of that derivative has a supercuspidal support whose underlying set is the support of a terminal truncation of $\Delta$, possibly empty.

## The top line

`segmentOppositeEndpoints` embeds $\pi$ in the decreasing induction. In that order a later factor cannot be a unit positive twist of an earlier one, by injectivity of integral twists. Restrict the embedding to the mirabolic subgroup and take its nonzero image. `orderedCuspidalProductNoDegenerateSubmodules` gives a nonzero full derivative of this image. Transport along the range isomorphism and the restriction comparison gives nonvanishing for $\pi$. Irreducibility gives admissibility by `CuspidalSupport.cuspidalEmbedding`. The multiplicity-one result `topDerivativeLineEquiv` now gives the dimension. This adapts the argument of `Langlands.Representation.Classification.SegmentHeadTopDerivative`.

## The other orders

At order zero the quotient map to the supplied head realizes the original cuspidal content as support. At full order the line has finite length and the residual group has rank zero, so the support is empty.

For $0<k<mr$ take the two-block Jacquet module of sizes $mr-k$ and $k$. If $r$ does not divide $k$, `uniformJacquetVanishing` applies to the head as a subquotient of the uniform cuspidal induction. The derivative then vanishes. Otherwise `divisibleBlockSegmentJacquet` identifies the module with a tensor of two heads. The second has a one-dimensional top derivative, so `derivative_iso_first_of_twoBlockJacquet` identifies the derivative with the first block up to the rank identification. Its length is $(mr-k)/r$ and its base has index $m-(mr-k)/r$ in $\Delta$. This makes it a terminal segment. Transport of irreducibility and support across the rank identification finishes the proof.

This two-block calculation uses the comparison method of the all-field `SegmentSocleDerivativeProof` with the head half of the divisible Jacquet formula. The orientation of the retained subsegment follows from that formula.
