# The irreducible socle formula for overlapping segments

Module `Langlands.Covering.KazhdanPatterson.KPSegmentLinkedSocleOverlap`.

`KPNestedSegmentsCommuteFor` packages irreducibility and commutation of
products of segment socles when the segments have the same cuspidal rank
and one is weakly contained in the other.

On a common interval presentation of two overlapping segments, write \(E\)
for the first interval, \(V\) for the second, \(J\) for the intersection, \(U\)
for the union, and \(R\) for the piece of \(V\) strictly to the right of \(E\).
The two splits at the end of \(E\) identify \(V\) with the concatenation of
\(J\) and \(R\), and \(U\) with the concatenation of \(E\) and \(R\).
`exists_initialSplit_product` supplies the resulting embeddings of \(Z(V)\)
and \(Z(U)\) into products of the pieces. The proof transports the tail
factor between the two presentations of \(R\).

`KPProductCalculus.isIrreducibleSocle_overlapPresentation` uses the
containments \(J\subseteq E\) and \(J\subseteq U\) to obtain the commuting
pair \(Z(J),Z(E)\) and the irreducibility of \(Z(J)\times Z(U)\). The weak
cuspidal support of \(Z(R)\) is disjoint from those of \(Z(J)\) and \(Z(E)\).
The first weak class of \(E\) occurs in every Jacquet head of \(Z(E)\) and is
absent from \(J\). The three-block criterion then gives Jacquet multiplicity
one for \(Z(J)\times Z(E)\times Z(R)\). The two embeddings and the socle
transfer identify \(Z(J)\times Z(U)\) as the irreducible socle of
\(Z(E)\times Z(V)\), with both products at the same outer character.

`KPProductCalculus.isIrreducibleSocle_of_precedes_of_overlap` applies this
calculation to the common interval presentation and transports the four
segment factors along weak equivalences. The ambient representations and
outer character have the original total degree throughout this transport.

## Mathematical origin

The socle formula is the nonempty-intersection case of Kaplan–Lapid–Zou,
Proposition 7.4. The proof uses the splittings furnished by the segment
construction in §7.1, the Jacquet multiplicity argument of §5.5, and
induction in stages from Proposition 5.2(4). The hypothesis on the weakly
nested pairs isolates the contained-segment case of the irreducibility
argument of Lapid–Mínguez, Appendix A, Lemma A.7. Their Lemma A.9 gives the
linked formula for inner forms.
