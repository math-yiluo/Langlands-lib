# Strong endpoints from a multiplicity-one exact image

Let \(J\) be an exact functor and let \(T\) be an irreducible
test representation occurring once in \(J A\), for \(A\) of
finite length. Suppose \(T\) occurs in the image of every
irreducible subrepresentation of \(A\). Then any such
subrepresentation is its strong socle and occurs once in \(A\).

If \(B\) has the same composition factors as \(A\), the same
test can identify the strong head of \(B\). Assume \(T\) occurs
in the image of every irreducible quotient of \(B\) and take one
such quotient. Matching composition factors transfers each of
these quotients to an irreducible subquotient of \(A\). The
exact-image count identifies all their isomorphism types with
the tested subrepresentation of \(A\). Matching composition
factors also transfers its multiplicity one to \(B\).

The proof uses `multiplicity_one_of_exactImage` for the
isomorphism class and the source count. Applied to the underlying
representation functor, `multiplicityOneSocleCore` and
`multiplicityOneHeadCore` make the embeddings have the same
image in \(A\) and the quotient maps have the same kernel in \(B\).
Thus these conclusions retain the actual subobject and quotient
relations. For parabolic induction the exact functor can be Jacquet
restriction, with subobject and quotient detection supplied by the
two adjunctions.
