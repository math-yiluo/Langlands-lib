# Proof of the multisegment character calculation

`segmentParameter` assigns each segment its piece with real exponent equal to half the stored integer midpoint. The projected multiset is exactly the original multiset of pieces. Induction over the segments shows that the zero-exponent multiset maps to the pieces of `centralPart`.

For the nonzero exponents the proof compares character sums. Induction separates the three signs. A positive midpoint retains its piece, a zero midpoint contributes nothing, and a negative midpoint uses the character hypothesis for the opposite segment. This works at every argument, hence also at the transformed argument for the conjugate dual. Applying `paired_total` gives the full paired character of the rearranged positive part. The direct sum presentations now give the hypotheses of `StandardParameter.difference`.
