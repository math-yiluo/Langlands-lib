# The product of the local real factors

`DescentProductStatement` gives the orthogonal sum calculation in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VI.6.10, printed pp. 723–724, (8), (10) and (11).

Take pairwise orthogonal subspaces $P_i$ spanning a finite-dimensional real
inner product space $E$, for a finite index set. For each $i$, let $R_i$ and
$L_i$ be subspaces of $P_i$. Write $R=\sum_iR_i$ and $L=\sum_iL_i$. Then

$$R\cap L=\sum_i(R_i\cap L_i),\qquad
 R+L=E\quad\Longleftrightarrow\quad \forall i,\ R_i+L_i=P_i,$$

where the equivalence concerns the spanning condition. Moreover

$$\mathrm{dDescent}(R,R\cap L,E,L)=
 \prod_i \mathrm{dDescent}(R_i,R_i\cap L_i,P_i,L_i).$$

The determinant on each summand uses orthogonal complements relative to $P_i$,
implemented by intersecting an ambient orthogonal complement with $P_i$.
`GMFamily.dDescent` includes the zero value for a mismatch of dimensions.
The product identity includes that case.

For (10), take $P_i$ to be the split components of the smallest local Levi
subgroups, inside their orthogonal sum. The formula then separates the second
factor in `DescentVolumeStatement` over the places. The statement concerns the
real spaces after their identification, leaving the ellipticity and dual
centre calculations separate.
