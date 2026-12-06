# Scalar extension in group cohomology from a convex Čech cover

The proposition `Langlands.Analysis.CechGroupCohomologyBaseChangeStatement`
concerns a group-indexed convex open cover of a convex union in a
finite-dimensional real normed space. Its ordered nerve is stable under
left translation. The identity open is nonempty and meets only finitely
many members of the cover. For an extension \(K \subset L\) of fields with
\(K\) of characteristic zero and a \(K\)-representation \(A\), the map
\[
L \otimes_K H^q(G,A) \longrightarrow H^q(G,L \otimes_K A)
\]
induced by \(a \mapsto 1 \otimes a\) is bijective in each degree.

The proof uses a \(K\)-basis of \(L\) to identify the restriction of the
scalar-extended representation with a direct sum of copies of \(A\).
The basis identifies the restriction of \(L \otimes_K H^q(G,A)\) with a
direct sum of copies of \(H^q(G,A)\) in the same way. On a basis summand,
the scalar extension map agrees with the cohomology map of the
coefficient inclusion. This follows from naturality of the restriction
of scalars isomorphism and compatibility of group cohomology with
scalar multiples of the identity map.

The convex-cover exactness theorem applies to \(A\) and its direct sum
after restriction to \(\mathbb Q\). The direct sum comparison for the
Čech cover gives the claimed bijectivity.
