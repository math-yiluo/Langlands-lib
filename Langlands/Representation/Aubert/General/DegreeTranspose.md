# Invariant forms in one homogeneous degree

For the normalized induction–Jacquet complex of AGIKMS, Appendix B, §§B.1–2, the degree $k$ object is the product of the summands indexed by sets of $k$ removed roots. For smooth representations $A,B$, `IsDegreeTranspose` compares invariant forms on the degree of $A$ paired with $B$ and the degree of $B$ paired with $A$. It imposes the orbit-section identity of `OrbitTranspose.IsTranspose` separately on each summand.

`finiteProductInclusion` inserts one factor by zero extension. `finiteProductDesc` combines maps out of the factors by summation. Both are equivariant because the action is coordinatewise. Maps out of the product agree if they agree after every inclusion. Consequently `degree_form_ext` can test equality on the localized orbit sections of individual summands. The transposition relation is symmetric. Given integral induction duality for each parabolic over the whole group, `exists_degreeTranspose` applies `OrbitTranspose.exists_transpose` separately to the summands, then combines the resulting maps by finite summation.

These are internal finite-product consequences of transposition on individual terms, used to study the comparison of Theorem B.2.3(5), pp. 158–159.
