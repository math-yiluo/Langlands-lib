# Opposite representatives and products of Weyl lifts

The quotient in `ArchimedeanWeyl` is a space of left cosets in the target
radical. To multiply representatives in two such quotients, one needs the
first representative to stay in the next radical after conjugation by the
second lift. This module derives a choice with that property from the
split-flow description of the radicals.

For a lift \(w:P\to Q\), `complement` is the subgroup
\(N_Q\cap w\bar N_P w^{-1}\) of \(N_Q\). Contraction by the negative
regular element characterizes \(N_P\). For the converse implication one
restricts the flow to natural times and uses contraction by powers of the
regular unit. Passing to the opposite pair gives the characterization of
\(\bar N_P\). An element of both radicals contracts under the zero flow
by monotonicity, so it is the identity. This proves `disjoint_complement`.
Under `HasOppositeRepresentatives` each coset therefore has exactly one
representative in the complement, giving `complementEquiv`.

For \(a:P\to Q\) and \(b:Q\to S\) satisfying `NoCancellation`,
`NoCancellation.move` transports the contracting flow for \(\bar N_P\)
to \(Q\). The root sign condition and flow monotonicity on \(N_Q\) give
contraction for the pullback of the negative regular element of \(S\).
Thus \(bub^{-1}\in N_S\) for every \(u\) in the complement of \(a\).
Given opposite representatives for both lifts and a specified correction
\(z\) with \(c=ba z\) on representatives, `NoCancellation.product`
constructs the `Product` chart using \(bub^{-1}v\). This construction
alone asserts no measure identity.
