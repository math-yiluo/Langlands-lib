# Comparing the unramified embeddings

`completedPointDescent` proves [the completed point descent
statement](CompletedPointDescent.md) `CompletedPointDescentStatement`, the
functorial point comparison used in the setting of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Proposition 8.2.5 and Lemma 8.2.6
(printed pp. 144–145). Ngô computes with points over \(\bar F_v\), the
completion of \(F\otimes_k\bar k\) (printed p. 142), and with their
\(\sigma\)-conjugation. Here the completion \(L\) of the inertia fixed
field plays that role, and the proof relates its points to inertia
invariants of separable points.

Write \(K\) for the separable closure of \(F\), \(U\) for the inertia
fixed field and \(L\) for its completion. Two maps satisfying
`IsCompletedPointMap` must use the same field embedding \(U\to L\),
since its values are prescribed. Their lifts of each inertia invariant
to \(U\) coincide by injectivity of extension to \(K\)
(`relativeExtend_injective`). Extending to \(L\) proves uniqueness
(`uniqueMap`).

For a lift of geometric Frobenius, `completedPoints` gives an embedding
into the group of coefficient points over \(L\). Compose it with the
inverse of `baseChangeCoeffEquiv` to get the map on rational points of
the base change. This equivalence intertwines the actions, so it
preserves and reflects every period. Restrict it to the fixed groups
to carry over the fixed point comparison. The formula on \(F\)-points
follows from the compatibility of `rationalExtend` with this equivalence.
Existence of one lift suffices to obtain the map. Uniqueness identifies
it with the map constructed for any other lift (`pointAction`).

For a homomorphism \(f:G\to H\), the image of an inertia invariant is
inertia invariant by naturality of coefficient extension. The \(U\)-point
used for its image is the image of the original \(U\)-point, as seen
after extending to \(K\). Extending this equality to \(L\) proves the
commutative square (`mapsCommute`).

Finally, if \(f_L(z)=j_H(b)\), the right side has a positive period.
When \(f_L\) is injective, equivariance gives the same period for \(z\).
Thus \(z=j_G(a)\) for some \(a\), and the square and injectivity of
\(j_H\) give \(f_K(a)=b\).
