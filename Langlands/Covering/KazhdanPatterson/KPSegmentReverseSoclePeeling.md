# Peeling the later segment in the reverse-product socle

Module `Langlands.Covering.KazhdanPatterson.KPSegmentReverseSoclePeeling`.

`IsSubrepresentationOfKPPairProduct` expresses an embedding into an
ordered two-factor product at a given outer character.
`KPProductCalculus.socle_isSubrepresentationOf_pair_of_leftSplit`
assumes that the irreducible representation \(V\) embeds in
\(X\times Y\), that the irreducible representation \(U\) embeds in
\(Y\times Z\), and that \(X\times Y\times Z\) has Jacquet multiplicity
one. It shows that the irreducible socle of \(V\times Z\) embeds in
\(X\times U\) at the same outer character. Induction in stages embeds
both products into \(X\times Y\times Z\), where the multiplicity
condition makes the image of the irreducible socle unique.

`KPProductCalculus.socle_isSubrepresentationOf_pair_of_peel_later`
applies this to \(Z(B)\times Z(A)\) when \(A\) precedes \(B\) and
\(B\) has more than one member. The split of \(B\) gives \(X\) from
its first member and \(Y\) from the remaining interval, with
\(Z=Z(A)\). The first weak class of \(A\) is absent from both pieces
of \(B\), which gives the three-block multiplicity condition. The
conclusion applies to any irreducible subrepresentation \(U\) of
\(Y\times Z(A)\).

The proof uses induction in stages from Kaplan, Lapid and Zou,
Proposition 5.2(4), and the Jacquet multiplicity and socle argument
from §5.5. The first-member splitting is the embedding used in
Lapid and Mínguez, Appendix A, Lemma A.9, equation (A.4).
[Kaplan, Lapid and Zou](https://doi.org/10.1090/ert/659)
