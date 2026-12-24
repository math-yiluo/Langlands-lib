# The semisimple term attached to a regular nilpotent

`Langlands.Endoscopy.Tempered.ClassicalIncidentChoiceStatement` specializes
`IncidentChoiceStatement` to the two classical matrix models of
`ClassicalSeparableSlicesStatement`. It is a derived criterion for the
regular orbital comparison in [AGIKMS, Appendix D.4](https://arxiv.org/abs/2410.13504v3),
pp. 188–189.

Over a characteristic-zero nonarchimedean local field take either

* the even special orthogonal model with `evenInvariant` (trace powers
  and Pfaffian), `EvenOrthogonal.lieTrace`, regular nilpotents with nonzero
  $2m$-th power and orbit dimension $2m(m+1)$, or
* the quasi-split unitary model of size $n+1$ with the half field traces
  of the matrix traces of $X^{j+1}$ twisted by `unitaryPowerWeight` for
  $0\le j\le n$, `UnitaryRegular.lieTrace`, regular nilpotents with nonzero
  $n$-th power and orbit dimension $(n+1)n$.

`MatrixIncidentData` supplies continuity and conjugation invariance of
the indicated map $\chi$, the commutator $d_X=[X,-]$ and coordinates
$C_x$ on each indicated nilpotent centralizer. Fix group Haar measure,
a local exponential chart, a unitary additive character $\psi$ and a
nonzero multiple $\beta$ of the indicated trace form. For a row $A$ of
orbital terms with representatives $X_j$ annihilated by separable
polynomials over the base field, the determinants
$D_j=\det(d_{X_j}\bmod\ker d_{X_j})$ are nonzero. There are positive
`SelfDualMass` coefficients $a_j$ for the given measures. Put
$u_j=|D_j|^{1/2}a_j$ using the residue-normalized absolute value.

Assume the row is nonempty and exhausts a single fiber of $\chi$ up to
conjugacy. Take a germ of the stated dimension with regular terms given
by orbital integrals at the indicated nilpotents $x_r$. Require distinct
conjugacy classes within each list. For each $x_r$ assume a compact open
additive subgroup $L$ whose annihilator under $(z,y)\mapsto
\psi(\beta(z,d_{x_r}y))$ is $L+\ker d_{x_r}$, and `FrameMass` with
nonzero ratio $dy(L)/db(C_{x_r}^{-1}L)$ for self-dual $dy$ and coordinate
Haar measure $db$.

For a nonzero scalar $s$ of norm less than one there is a function $R$
from the regular indices to the row indices such that
$$
x_r\in\overline{\{s^{2l}g^{-1}\cdot X_j:l\in\mathbb N,\ g\in G\}}
\quad\Longleftrightarrow\quad j=R(r).
$$
Each $u_{R(r)}$ is nonzero. For arbitrary complex weights $w$ the row has
`RegularSlices` with coefficients $w_{R(r)}/u_{R(r)}$. If one incident
index has $w_j=u_j$, the corresponding coefficient is one. In particular
weights $u_j t_j$ give coefficients $t_{R(r)}$ for any factors $t_j$.
