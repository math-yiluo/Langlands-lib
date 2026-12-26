# Relative density and the modulus of a filtration stabilizer

`Langlands.Endoscopy.Tempered.filteredConvergence` proves `FilteredConvergenceStatement`.

The matrices preserving the filtration form a subalgebra $S$. It is closed by finite dimensionality. Its preimage in the group is $P$, and its intersection with $L$ is $R_0$. Both the matrices of elements of $P$ and their inverses preserve every filtration step, so conjugation by $P$ induces linear automorphisms on each $R_k$.

Use the norm of the local field and the entrywise maximum matrix norm. The ultrametric inequality makes the latter submultiplicative. Apply `subalgebraChart` to restrict the given exponential chart to a chart from $R_0$ to $P$. This has two consequences.

1. For small $y\in R_0$, the inverse of the matrix of the chart value is $\exp(-y)$ by the product formula inside the exponential series ball. Its action on $x$ has matrix $\exp(-y)x\exp(y)$ and belongs to $R_2$. With the commutator lifts, `exponentialOrbit` therefore puts a neighborhood of $x$ in $R_2$ inside the orbit.
2. For $g\in P$, `exponentialModulus` identifies the modular character of $P$ at $g$ with the absolute determinant of conjugation on $R_0$.

Apply the density identity to the conjugation automorphisms on $R_{-1}$, $R_0$, and $R_2$. The second consequence rewrites its left determinant as the modular character. The first supplies an orbit neighborhood at a point of positive weight. Finally $R_2$ embeds as a closed subspace of $L$, and the left quotient by $P$ is compact by hypothesis, so `weightedOrbitConvergence` gives both integrability and the distribution.
