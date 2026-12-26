# Proof of the even orthogonal action properties

The theorem `evenAction` proves `EvenActionStatement`.

Let $A$ be the matrix algebra of size $2m+2$ over $F$, with its product
topology; this is its $F$-module topology (`isModuleTopology_matrix`). In
the units of $A$, the group `evenPoints m d` is the intersection of the
closed sets $\{g : g^{\mathsf T}Bg=B\}$ and $\{g : \det g=1\}$, where $B$ is
the Gram matrix `gram m d`. The first is closed by continuity of the
inclusion of units, transpose and matrix multiplication, and the second by
continuity of the determinant.

The action `evenAdjoint` is conjugation, so `AdjointTopology.properties`
applies to this closed subgroup acting on `lieSpace m d`. Its only
remaining hypothesis, right invariance of Haar measures on the stabilizer
of $0$, is the first clause of `evenOrbit` (the proof of
`EvenOrbitStatement`) at $x=0$.
