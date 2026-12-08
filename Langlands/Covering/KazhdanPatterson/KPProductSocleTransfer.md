# Socle transfer through three-block products

Module `Langlands.Covering.KazhdanPatterson.KPProductSocleTransfer`.

`IsKPPairProduct` abbreviates `IsKPInducedProduct` for a block shape with two
positive parts and the indicated ordered factors.

`IsKPInducedProduct.isIrreducibleSocle_of_jacquetMultiplicityOne` takes an
irreducible subrepresentation of an induced product and identifies it with
the product's irreducible socle under the Jacquet multiplicity-one hypothesis.
Adjunction and the multiplicity-one socle theorem give the unique irreducible
subrepresentation. `Classification.multiplicityOneSocleCore` gives uniqueness
of its image, as required by `Classification.IsIrreducibleSocle`.

`IsKPInducedProduct.isIrreducibleSocle_of_isSubrepresentation` restricts the
irreducible socle of an ambient representation to a subrepresentation given
by an induced product of positive total rank. The product is nonzero and of
finite length, so it admits an irreducible subrepresentation. Its image in the
ambient representation is the ambient socle. The injectivity of the ambient
embedding gives uniqueness of the image in the product.

`KPProductCalculus.isIrreducibleSocle_of_pairEmbeddings` takes irreducible
representations \(V\) and \(U\) embedded in \(X\times Z\) and \(Y\times Z\),
respectively, with \(X,Y,Z\) irreducible. Suppose \(X\times Y\) and \(Y\times X\)
have a common irreducible realization, \(X\times U\) is irreducible, and the
triple \(X\times Y\times Z\) has Jacquet multiplicity one. The scalar identities
ensure that the needed triple products and the product \((X\times Y)\times Z\)
exist at the chosen outer character. Induction in stages and exactness embed
\(Y\times V\) in \(Y\times X\times Z\) and \(X\times U\) in \(X\times Y\times Z\).
The common realization of the first pair identifies the two triple products.
The preceding lemmas identify \(X\times U\) as the irreducible socle of the
triple product and then of \(Y\times V\).

## Mathematical origin

The argument combines the exactness and induction-in-stages properties of
Kaplan–Lapid–Zou, Proposition 5.2(1) and (4), with the Jacquet multiplicity
and socle argument of §5.5, Lemma 5.8. The triple-product calculation isolates
an embedding argument for the overlapping-segment socle formula of
Proposition 7.4. The corresponding linked-segment formula for inner forms is
the subject of Lapid–Mínguez, Appendix A, Lemma A.9.
