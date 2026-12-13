# Matching under conjugation in the inducing group

`cyclicInductionMatchingConjugationAtRank` proves `CyclicInductionMatchingConjugationStatement` for two independent field universes. Suppose the restriction of γ is regular semisimple and the kernel of κ is the norm subgroup. If the given tests match at \(x^{-1}\gamma x\) in the sense of `KappaMatchAtRank`, they match at γ. The tests need no conjugation invariance.

The proof uses `kappaMatchAtRank_iff` to pass to the product rank. The continuous reindexing isomorphism pushes the base Haar measure forward to a Haar measure and pulls the base test back by its inverse. The product-rank theorem `cyclicInductionMatchingConjugation` now applies, and the same equivalence returns the result in the given rank.
