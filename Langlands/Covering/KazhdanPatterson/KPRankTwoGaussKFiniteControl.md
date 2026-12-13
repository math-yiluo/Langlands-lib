# Whittaker comparison for compact-finite sections

`kpRankTwoGaussCompactSections` consists of the rank-two Eisenstein sections
whose translates under the preimage of the standard archimedean compact
subgroup span a finite-dimensional space. This is the space used throughout
`KPEisensteinWhittakerContinuationKFiniteProperties`, including the domain
of the residue operator.

`hasKPRankTwoGaussLocalComparison_of_completedWhittakerKFinite` assumes
these properties from Kazhdan and Patterson, *Metaplectic forms*, Theorem
II.2.3, the Eisenstein continuation on this space and the existence of
its residue in the exceptional case. For a section in this space it also
assumes the comparison
\[
  H(\nu)\Lambda(1+n(\nu_0-\nu_1))W(\nu)=M(\nu)G(\nu_0-\nu_1)
\]
on the dominant part of the specified domain of regular parameters, with
\(H,M\) entire and \(M(0)\ne0\). Here \(W\) is the Whittaker coefficient
at the identity. The conclusion is `HasKPRankTwoGaussLocalComparison`.

The proof reduces all positive-root conditions and products to the single
pair \((0,1)\). It specializes regularity at zero and evaluates the exceptional
limit using the given residue. The resulting hypotheses are precisely those
of `hasKPRankTwoGaussLocalComparison_of_rankTwoControl`, which handles the
meromorphic quotient and the local bounds.
