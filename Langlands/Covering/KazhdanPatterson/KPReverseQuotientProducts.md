# Reassociating embeddings and reversed quotients of products

The predicate `IsKPSubrepresentationAndReverseQuotient` says that a
representation \(X\) embeds into the product of \((A,B)\) and is a
quotient of the product of \((B,A)\) at the same ambient central
character. Both blocks have positive rank. Each `IsKPInducedProduct`
witness is isomorphic to normalized induction of an irreducible
metaplectic tensor witness. For irreducible factors this realizes the
product with the prescribed character in the cited results.

For irreducible \(X,A,B\), `KPProductCalculus` gives the scalar power
values of the forward product as the products of those of \(A\) and
\(B\). Pulling back along the embedding gives the same values for
\(X\).

For nonzero finite-length \(X\), the lemma for irreducible \(A,B\) with
disjoint weak cuspidal supports uses
`KPJacquetInductionSupportCriterionFor` and
`KPProductIrreducibilityCriterionFor` for the given family. Disjointness
forces the support matrices to be diagonal. The support criterion then
gives multiplicity one of each inducing tensor witness in the standard
Jacquet module of its induction. The irreducibility criterion applies to
that multiplicity and the two maps.

Both reassociation lemmas use `KPProductCalculus` and assume that
\(A,B,C,S,T\) are irreducible. For right reassociation \(S\) has the two
maps for \((A,B)\), \(X\) has the two maps for \((S,C)\), and \(T\)
realizes the products in both orders of \(B,C\) at a common character.
Scalar power equalities give forward and reverse triple products and
regrouped pair products at the character of \(X\). Induction in stages
carries the maps involving \(S\) to the triple products and identifies
those products with the pair products involving \(T\). Composing the
maps gives the two maps for \(X\) and \((A,T)\).

For left reassociation \(T\) has the two maps for \((B,C)\), \(X\) has
the two maps for \((A,T)\), and \(S\) realizes the products in both orders
of \(A,B\) at a common character. The same scalar identities and
induction in stages give the two maps for \(X\) and \((S,C)\). Both
reassociations retain the ambient character for the two maps of \(X\).

The map constructions follow the induction-in-stages step in the proof
of Lapid and Mínguez, *On parabolic induction on inner forms*, Appendix A,
Lemma A.7, with the two maps in Lemma A.8, manuscript pp. 49–50. The
coordinate support argument for multiplicity one uses the geometric
lemma filtration in Kaplan, Lapid, and Zou, Proposition 5.7, p. 1071.
Corollary 5.9 on that page gives the disjoint-support consequence, and
Corollary 5.5, p. 1070, applies the resulting Jacquet multiplicity to the
two maps.
