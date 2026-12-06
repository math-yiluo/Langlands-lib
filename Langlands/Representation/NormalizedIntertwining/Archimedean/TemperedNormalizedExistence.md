# Meromorphic normalized presentations for tempered blocks

Mœglin–Waldspurger, *Le spectre résiduel de GL(n)* (1989), §I.1, p. 607,
defines the normalized operator by rescaling the standard intertwining
operator. `TemperedNormalizedPresentationExistence` expresses the resulting
meromorphic presentation assertion for irreducible admissible tempered blocks.
The real and complex lemmas derive it from existence of unnormalized
presentations.

Choose a zero-real-exponent Langlands parameter for each block. The shifted
reciprocal local \(L\)-factors give a nonzero normalizing numerator at
\(s=0\). Its nonvanishing locus is open, and the denominator of the unnormalized
presentation is nonzero on a dense set by the identity principle. This
intersection gives a point where the product denominator of
`normalizePresentation` is nonzero. The entire epsilon factors give the
holomorphy of the rescaled compact chart. The resulting presentation exists
meromorphically on the whole parameter space.
