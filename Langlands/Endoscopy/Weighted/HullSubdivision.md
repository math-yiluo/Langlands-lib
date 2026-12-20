# Subdivision with the original vertices

For a finite set \(S\) in a real normed vector space,
`IsVertexSubdivision S C` means that the members of the finite family \(C\)
are subsets of \(S\) whose augmented vectors \((1,y)\) are linearly
independent. Their convex hulls must cover the hull of \(S\), and two such
hulls must meet only along the hull of their common vertices. The reverse
inclusion at each intersection follows from monotonicity. The family can
include simplices of different dimensions.

`exists_vertexSubdivision` proves existence by an elementary choice of
convex coordinates. Keeping the original vertices allows one to preserve
an additive restriction on possible vertices, as occurs for projected
valuation heights in Arthur weights.

Fix a linear order. Call \(s\subseteq S\) good if every direction \(d\)
with
\[
\sum_{y\in S}d_y=0,\qquad \sum_{y\in S}d_y y=0,\qquad
d_y\geq 0\quad(y\in S\setminus s)
\]
has negative first nonzero entry on \(S\), if any. Take all good subsets.
For \(x\) in the convex hull of \(S\), choose lexicographically maximal
convex coordinates \(w\) of \(x\) on \(S\). The feasible coordinates form
a nonempty compact set in the product of unit intervals, so each successive
maximum is attained on the compact set left by the preceding choices.
The positive support of \(w\) is good. Indeed, for any direction as above,
\(w+\epsilon d\) on \(S\) remains feasible for sufficiently small positive
\(\epsilon\), which rules out a positive first change. This proves coverage.

If \(d\) satisfies the conditions for a good \(s\) and \(-d\) satisfies
them for a good \(t\), neither sign can occur first, so \(d\) vanishes on
\(S\). Applying this with \(s=t\) to a relation between the augmented
vectors proves independence. Applying it to the difference of two convex
representations of the same point, extended by zero, shows that the
coefficients agree and are supported on the intersection. This proves
the common face property.
