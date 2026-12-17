# Semilinear involutions of the paired Clifford algebra

The real and diagram actions in `EllipticVector.Actions` call for two different symmetries of the same hyperbolic space. `EllipticClifford.Symmetry` records an involutive ring endomorphism $s$ of the complex numbers and an involutive permutation $p$ of the axes. The latter preserves the grading and commutes with the exchange of opposite axes. The degree condition will control the positive and negative subgroups.

On vectors the formula is $T(x)_i=s(x_{p(i)})$. Reindexing the polar form by $p$ gives $B(Tx,Tx)=s(B(x,x))$. Dividing by two shows that $Q(Tx)=s(Q(x))$. With scalars on the target Clifford algebra acting through $s$, the map $x\mapsto\iota(Tx)$ is linear and satisfies the defining quadratic relation. The Clifford universal property then gives the ring map `Symmetry.onCl` with the prescribed actions on scalars and vectors.

Induction on the Clifford generators proves involutivity and compatibility with reversion and the grade involution. The same induction proves that two such extensions commute if their scalar actions commute and their permutations commute. Finally the unit vector at $i$ goes to the one at $p(i)$, so the blade of the shear from $j$ to $i$ goes to the blade from $p(j)$ to $p(i)$.
