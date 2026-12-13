# The product formula with a factored Eisenstein section

`exists_kpRankTwoWhittakerFactoredEquation` supplies the sections for the application of Corollary II.2.4 in the calculation of Theorem II.3.1 of Kazhdan and Patterson, *Metaplectic forms*. It assumes the rank-two Eisenstein Whittaker product formula and the indicated local and group hypotheses.

Take the exceptional set of places to consist of the distinguished finite places and all infinite places. For any choice of complex flat families with the given weights, `exists_kpRankTwoWhittakerSections` gives the induced tensor and its torus sum. Specializing the flat product decomposition to parameter zero allows `exists_kpRankTwoWhittakerFiniteFactor` to give the same finite function for all these sums.

For the chosen family with nonvanishing initial complex Jacquet integrals, the sum is right invariant at each omitted place. In fact the local embedding of a level element there lies in the adelic level away from the exceptional set. Right invariance of the tensor then holds in every term of the sum. Finally `exists_kpRankTwoWhittakerProductEquation` gives the equality on the right half-plane with the entire nonvanishing multiplier.
