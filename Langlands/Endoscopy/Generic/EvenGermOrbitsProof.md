# Assembling the even orthogonal nilpotent fiber

`evenGermOrbits` proves `EvenGermOrbitsStatement` by applying `regularGerm` to the adjoint action of `evenPoints m d` on `lieSpace m d`. The fiber $N$ is the nilpotent cone, a nilpotent $y$ counts as regular when $y^{2m} \ne 0$, the regular dimension is $2m(m+1)$, and `dim y` is the $F$-rank of the commutator map $Z \mapsto yZ - Zy$ restricted to `lieSpace m d`.

The inputs of `regularGerm` come from the following results.

- `evenRepresentatives` chooses a finite family of nilpotent representatives $x_a$ satisfying `EvenNegative`, with $x_a^{2m} \ne 0$ and $x_{a_0} = X$. A nilpotent with nonzero $2m$-th power lies in the orbit of exactly one $x_a$.
- `evenOrbitOpen` gives a continuous invariant map $\chi$ whose fiber through zero is the nilpotent cone. In that cone, the orbit of each nilpotent $y$ with $y^{2m} \ne 0$ has closed complement.
- `evenNilFinite` shows that the nilpotent cone is a finite union of orbits.
- `evenRegularRank` gives the commutator rank $2m(m+1)$ at nilpotents with $y^{2m} \ne 0$. `evenLowerRank` gives a strictly smaller rank when $y^{2m} = 0$.
- `evenAction` provides second countability of the group, which `evenOrbit` requires. `evenOrbit` gives `OrbitModulus` at each nilpotent with exponent equal to its commutator rank.

The hypothesis giving a quotient orbital distribution at every nilpotent is passed on unchanged. The prescribed distribution $R_0$ at $X$ is transported to $x_{a_0}$ along $x_{a_0} = X$, so the character germ keeps $R_0$ as its distinguished regular distribution. The conclusion combines these data with the output of `regularGerm`.
