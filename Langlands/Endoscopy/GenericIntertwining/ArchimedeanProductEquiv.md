# The length-additive chart is a bijection

Let \(a:P\to Q\), \(b:Q\to S\) have no cancellation, and suppose
\(c:P\to S\) has representative \(ba z\) for \(z\) in the zero Levi
of \(P\). Given opposite representatives for \(a,b\), the chart in
`ArchimedeanOppositeProduct` gives a bijection `NoCancellation.productEquiv`
from the product of the two integration domains onto the domain for \(c\).
This is a group-theoretic result. It uses no measure normalization.

Write \(u,v\) for the complementary representatives of the two arguments.
The proof first shows that \(bub^{-1}v\) belongs to the complement of \(c\).
For \(v\) this requires
\(a^{-1}b^{-1}vba\in\bar N_P\). The element \(b^{-1}vb\) belongs to
\(\bar N_Q\) and contracts along the pullback of the negative regular
element for \(S\). On the opposite pair the relevant roots are negatives
of inversions of \(b\). The no-cancellation condition therefore allows
the contracting direction to be changed to the transport of the regular
element for \(P\). This proves `move_opposite`. Conjugation by \(z^{-1}\)
preserves both radicals at \(P\).

Equality of classes for \(c\) now gives equality of representatives by
disjointness. Projecting them to the quotient for \(b\) recovers the
second argument. Cancellation then recovers the first. For surjectivity,
factor an arbitrary element of \(N_S\) first using `radical_factor` for
\(b\) and then for \(a\). The remaining left factor comes from \(N_P\)
and disappears on the quotient for \(c\). The resulting representatives
also prove `hasOppositeRepresentatives` for the product.
