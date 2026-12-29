# Paired transporters through a restriction of charts

`PairedTransportersRestrictStatement` concerns four charts. $C$ and $M$ are charts for a tame grading over a local field $F$, and $E$ and $M'$ are charts for a tame grading over a local field $L$. The root index set of $C$ and $E$ is $R$ and that of $M$ and $M'$ is $S \subseteq R$. Rational homomorphisms $j : M.G \to C.G$ and $j' : M'.G \to E.G$ are given along which the charts restrict (`Chart.Restricts`). The statement asserts that if $g$ and $g'$ are paired transporters from $M$ and $M'$ (`Chart.PairedTransporters`), then their images $j(g)$ and $j'(g')$ are paired transporters from $C$ and $E$.

The statement assumes the prime and rank bound `WaldspurgerGood N (ringChar k)` and `finrank ℤ D.X ≤ N` used throughout the comparison. The argument sketched below does not use the bound in an essential way. It permits arguments that need $2$ to be invertible in the fields: when the character lattice has positive rank, `WaldspurgerGood` gives $N \ge 1$ and a residue characteristic at least $N + 2 \ge 3$.

## Mathematical content

- Since $j$ is defined over $F$, it commutes with the Galois action on geometric points. So $j(g)$ is fixed by the Galois group of the tame extension, and $j(g)^{-1}\sigma(j(g)) = j\bigl(g^{-1}\sigma(g)\bigr)$. The same holds for $j'$.
- `Chart.Restricts.torus` gives each torus point of $C$ as the image of a torus point of $M$ with the same character values. Conversely `Chart.Restricts.torus_reverse` shows that $j$ maps every torus point of $M$ to a torus point of $C$ with these character values.
- The image under $j$ of a rank-one lift of $M$ for a root $a \in S$ with scalar $c$ (`Chart.IsRootLift`) is a rank-one lift of $C$ for the root $a \in R$ with the same scalar. The root homomorphisms of $M$, composed with $j$ and conjugated by the chart conjugators, are root homomorphisms of $C$. The condition on their tangent vectors follows from the compatibility of the expansions in `Chart.Restricts`.
- Mapping the torus points and the lifts in this way, with the list of roots read in $R$, turns the data for $M$ and $M'$ into data for $C$ and $E$. The graded scalars are unchanged.

This file states the assertion and does not prove it.
