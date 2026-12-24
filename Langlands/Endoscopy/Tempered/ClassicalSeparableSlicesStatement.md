# Classical regular slices for arbitrary compatible quotient measures

`Langlands.Endoscopy.Tempered.ClassicalSeparableSlicesStatement` gives a
derived criterion for the regular orbital terms in
[AGIKMS, Appendix D.4](https://arxiv.org/abs/2410.13504v3), pp. 188–189.
It uses the two nonarchimedean characteristic-zero models of
`ClassicalDiscriminantSlicesStatement`.

* For the even orthogonal group use the trace and Pfaffian invariants
  `evenInvariant`, the form `EvenOrthogonal.lieTrace`, nilpotents with
  nonzero $2m$-th power, and dimension $2m(m+1)$.
* For the quasi-split unitary group of size $n+1$ use half field traces
  of matrix traces of the powers $X^{j+1}$ twisted by `unitaryPowerWeight`
  for $0\le j\le n$, the form `UnitaryRegular.lieTrace`, nilpotents with
  nonzero $n$-th power, and dimension $(n+1)n$.

In each case `MatrixSeparableData` supplies a continuous conjugation
invariant map $\chi$ as specified above, the commutator $d_X=[X,-]$, and
coordinates $C_x$ identifying the coordinate space with the Lie centralizer
at each indicated nilpotent $x$.

Fix a local exponential chart, a unitary additive character $\psi$ and a
nonzero multiple $\beta$ of the indicated trace form. Take a row of
orbital terms with representatives $X_j$ admitting separable annihilating
polynomials over the base field. Each quotient determinant
$D_j=\det(d_{X_j}\bmod\ker d_{X_j})$ is nonzero. The given compatible
quotient measures have positive `SelfDualMass` coefficients $a_j$, chosen
before any weights or germ.

Suppose the row is nonempty and represents a whole fiber of $\chi$,
and the regular terms of a germ of the stated dimension are orbital
integrals at the indicated nilpotents $x_r$. Require disjoint conjugacy
classes within each list. Take self-dual measure $dy$ for $\psi,\beta$
and additive Haar measure $db$ on the coordinates. At each $x_r$ assume a
compact open additive subgroup $L$ satisfying
$$
\{y:\psi(\beta(L,d_{x_r}y))=1\}=L+\ker d_{x_r},
$$
with `FrameMass` given by the nonzero ratio $dy(L)/db(C_{x_r}^{-1}L)$.
For $s\ne0$ with $|s|<1$, impose
$$
w_j=\Delta_r\sqrt{|D_j|_F}\,a_j
$$
whenever $x_r$ is in the closure of the conjugates of $s^{2l}X_j$ for
$l\ge 0$. Here $|\cdot|_F$ is residue-normalized. Then the original row
with weights $w$ satisfies `RegularSlices` for that germ, $s$ and $\Delta$.
The relation between the chosen weights and the mass coefficients remains
an input.
