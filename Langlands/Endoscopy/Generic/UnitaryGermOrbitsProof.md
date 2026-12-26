# Assembling the unitary nilpotent fiber

`unitaryGermOrbits` proves `UnitaryGermOrbitsStatement` by applying `regularGerm` to the adjoint action of the quasi-split unitary group `groupOf (conjugation a) (n+1)` on `lieSpace a (n+1)`, with the spectral norm on the quadratic extension `Extension a`. The fiber $N$ is the nilpotent cone, a nilpotent $y$ counts as regular when $y^n \ne 0$, the regular dimension is $(n+1)n$, and `dim y` is the $F$-rank of the commutator map $Z \mapsto yZ - Zy$ restricted to `lieSpace a (n+1)`.

The inputs of `regularGerm` come from the following results.

- `unitaryRepresentatives` chooses a finite family of nilpotent representatives $x_j$ with $x_j^n \ne 0$ and $x_{a_0} = X$, each the transpose of `upper t` for some $t$ with nonzero entries. A nilpotent with nonzero $n$-th power lies in the orbit of exactly one $x_j$.
- `unitaryOrbitOpen` gives a continuous invariant map $\chi$ whose fiber through zero is the nilpotent cone. In that cone, the orbit of each nilpotent $y$ with $y^n \ne 0$ has closed complement.
- `unitaryNilFinite` shows that the nilpotent cone is a finite union of orbits.
- `unitaryRegularRank`, applied in size $n+1$, gives the commutator rank $(n+1)n$ at nilpotents with $y^n \ne 0$. `unitaryLowerRank` gives a strictly smaller rank when $y^n = 0$.
- `unitaryAction` provides second countability of the group, which `unitaryOrbit` requires. `unitaryOrbit` gives `OrbitModulus` at each nilpotent with exponent equal to its commutator rank.

The hypothesis giving a quotient orbital distribution at every nilpotent is passed on unchanged. The prescribed distribution $R_0$ at $X$ is transported to $x_{a_0}$ along $x_{a_0} = X$, so the character germ keeps $R_0$ as its distinguished regular distribution. The conclusion combines these data with the output of `regularGerm`.
