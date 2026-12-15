# Compact generators from reduced restricted roots

For a minimal parabolic pair, `span_compactGenerators` shows that three families span
the real compact Lie algebra over $\mathbb R$.

* Compact vectors in the zero restricted weight space.
* The compact generators of normalized triples for reduced restricted roots.
* Brackets of two generators from the second family.

This spanning result adapts the restricted root decomposition to the reduced-root tests
on fine compact types. Apply the linear map $p(X)=X+\theta X$ to the decomposition of
the full Lie algebra. Its image on the zero weight lies in the first family. For a
reduced root, normalization scales every nonzero vector into a triple, so its image
lies in the span of the second family.

For a nonreduced root, its half is reduced by `reduced_of_double_root`. Write each
vector as $[E,F]$ with both factors at the half root, using `double_root_bracket`.
Then $p([E,F])=[p(E),p(F)]-p([E,\theta F])$. The first term lies in the span of the
third family by bilinearity. The second comes from the zero weight. Finally $p$ acts
as multiplication by two on compact vectors, so the images span the compact algebra.
