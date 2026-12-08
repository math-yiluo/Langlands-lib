# Reassociating embeddings and reversed quotients of products

The predicate `IsKPSubrepresentationAndReverseQuotient` says that a
representation \(X\) embeds into an ordered product of \((A,B)\) and is
a quotient of a product of \((B,A)\), both at the same ambient central
character. For irreducible \(X,A,B\), its scalar power values are the
products of those of \(A\) and \(B\). For any nonzero finite-length
\(X\), irreducibility follows if \(A,B\) are irreducible and have
disjoint weak cuspidal supports. Disjointness gives Jacquet multiplicity
one, so the irreducibility criterion applies to the two maps.

The two reassociation lemmas use induction in stages to move a
parenthesis in a product of three irreducible factors. For example,
suppose \(S\) embeds into \(A\times B\) and is a quotient of
\(B\times A\), and \(X\) has the corresponding maps for \((S,C)\).
If \(T\) is an irreducible product of both \((B,C)\) and \((C,B)\),
then \(X\) embeds into \(A\times T\) and is a quotient of \(T\times A\).
In Lean, the scalar power equalities give realizations of the needed
triple and pair products at the original character. Induction in stages
carries the maps involving \(S\) to the triple products and identifies
those products with the pair products involving \(T\). Composing the
maps gives the desired embedding and quotient. The second lemma carries
out the other reassociation.

This is the induction-in-stages step of Lapid and Mínguez, Appendix A,
Lemma A.7, with the two maps appearing in Lemma A.8. The irreducibility
criterion for the Kazhdan–Patterson family is Kaplan, Lapid, and Zou,
Corollary 5.5.
