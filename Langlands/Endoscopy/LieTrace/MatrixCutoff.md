# Matrix cutoffs on a central quotient

Let $A$ be a central subgroup of a topological group $\Gamma$. For each
index $j$ in a finite set, take a continuous matrix representation $\sigma_j$
over an ultrametric normed field. `OnOrbitSpan` means that the matrices are
obtained in split coordinates $U,V$ on the span of the orbit of a coordinate
vector in an ambient representation $\rho$. In detail, $VU=1$,
$\sigma_j(g)=V\rho(g)U$, the image of $U$ is exactly that span and $A$
preserves the original coordinate line. These coordinates are designed for
`ParabolicProjectorStatement` when the center belongs to the line stabilizer.

`MatrixCutoffStatement` asserts that $A$ acts by scalars in each $\sigma_j$.
For any compact open $C\subseteq\Gamma$, all sets

$$
 \{Ag\in A\backslash\Gamma:\ Ag\cap C\ne\varnothing,\quad
   H(\sigma_j(g^{-1}))\le t_j\ \text{for every }j\}
$$

come from one finite list of compact open subsets of the image of $C$, with
a measurable choice of list index as a function of the real threshold vector
$t$. Here $H$ denotes `projectiveHeight`. The inverse in the test selects the
inward chamber displacement in the two-variable weight.

This is an internal construction for the compact truncations in Waldspurger
1995, V.2–5. The extra window $C$ provides compactness independently of the
faithfulness of the parabolic representations. Local constancy on $C$ reduces
the continuous family of thresholds to finitely many tests as required for
`InwardSelectionStatement`.
