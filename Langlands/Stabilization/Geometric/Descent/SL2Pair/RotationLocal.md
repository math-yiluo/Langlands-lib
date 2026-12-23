# Local conditions for rational conjugacy to the quarter turn

For the support of the rational sum of Arthur, *A stable trace formula II*,
§1, (1.4), one encounters integrality up to conjugation at each finite
place. `IntegralAt` asks for membership of each matrix entry in the local
valuation ring.

Suppose $x\in SL_2(\mathbb Q)$ and for each finite place $v$ there is a
$g_v\in SL_2(\mathbb Q_v)$ such that $g_v^{-1}xg_v$ is integral.
`integralAt_cofinite` applies the restricted product condition to each
of the four rational entries of $x$. Thus we can take $g_v=1$ at all but
finitely many places. The entries of these conjugators form finite adeles,
and their determinant equals one by evaluation at every place. Conjugating
by the resulting matrix gives integral entries everywhere
(`exists_adelic_integral_conjugate`).

With the further hypothesis of real $SL_2$ conjugacy to the quarter turn,
`isConj_rotation_of_local` applies the [oriented lattice argument](RotationLattice.md)
to deduce rational $SL_2$ conjugacy.
