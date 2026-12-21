# Reversing an ordinary comparison

`DualPair D X Y k l` records ordinary support and terminal comparisons in both
directions, using degree $k$ on $X$ and $l$ on $Y$. It isolates the two
ordinary factors needed for the opposite induction in AGIKMS, Theorem B.2.3(5)
(printed p. 159). Neither factor needs a twisted action. `DualPair.symm`
interchanges the factors and the two degrees.

For a positive rank $n$, `SupportAt.concentrated` obtains concentration of the
matrix cut complex from a finite length quasicuspidal cover of length $k+1$.
It uses the Jacquet block bound on each associated Levi, the injectivity and
exactness of the graded pieces below degree $k$, and vanishing above it.
`SupportAt.ofSubquotient` passes the same cover to any subquotient by
transitivity.

Write $D_n$ for `alternatingOperator`. The signed terminal class formula gives

$$[C^k(X)/\operatorname{im} d^{k-1}]=(-1)^{n-(k+1)}D_n[X],$$

with zero incoming image for $k=0$. If $Y$ is irreducible, the terminal
representation is isomorphic to $Y$ exactly when $D_n[X]=\pm[Y]$
(`SupportAt.dualAt_iff`). Indeed, an actual finite length representation
cannot have class $-[Y]$, and equality with $[Y]$ detects the isomorphism.
When both are irreducible, involutivity on classes gives the reverse
comparison at the given support degree of $Y$ (`DualAt.reverse` and
`DualPair.ofIrreducible`).

`DualPair.segment` applies this to the strong socle and head of the increasing
segment induction. Its inducing tensor is irreducible and cuspidal by
`segmentFactors_isIrreducible_isLeviCuspidal`. The embedding of the socle and
the quotient map to the head supply the two support witnesses, both of degree
$\operatorname{length}(\Delta)-1$. The signed class computation is
`Aubert.segmentSocleHead`.
