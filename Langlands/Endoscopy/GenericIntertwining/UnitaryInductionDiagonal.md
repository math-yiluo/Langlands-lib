# Triangular coordinates for induction from a subgroup of index two

`UnitaryBlocks.TriangularCoordinates` expresses upper triangularity by means of an integer height on the labels. When every input coordinate of height greater than that of $i$ vanishes, the output at $i$ must be the input there times the specified diagonal value. In particular no other entry of equal height contributes. For labels in bijection with a finite set, `UnitaryInductionDiagonalStatement` first asserts that sorting such coordinates gives `ArtinBlocks.DiagonalOn`.

Let $H$ have index two in $G$ and $V$ be a finite-dimensional complex representation of $H$. The remaining assertions concern the action of $w$ in the actual induction on equivariant functions.

* For $w\in H$ choose $s\notin H$. Given triangular coordinates at $w$ and $sws^{-1}$ with diagonals $a_i$ and $b_i$, induction gives two copies of the labels with values $a_i$ and $b_i$.
* For $w\notin H$ suppose the action at $w^2$ has diagonal $a_i^2$ for nonzero $a_i$. Then the induced action at $w$ has values $a_i$ and $-a_i$ on the two copies.

This is the finite-index representation calculation used for the mixed unitary blocks of AGIKMS, Appendix A.6, Lemma A.6.1. The two labels over an index match the two exchanged absolute root positions after separating the quadratic character.
