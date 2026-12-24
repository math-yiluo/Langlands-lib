# Regular slices for even special orthogonal and unitary Lie algebras

`Langlands.Endoscopy.Tempered.ClassicalDiscriminantSlicesStatement`
specializes the regular orbital comparison used in
[AGIKMS, Appendix D.4](https://arxiv.org/abs/2410.13504v3), pp. 188–189.
It is a derived criterion over nonarchimedean local fields of characteristic
zero. It uses the following two matrix models.

* For the even orthogonal model with parameters $m,d$, use `evenInvariant`
  (traces and Pfaffian), the trace form `EvenOrthogonal.lieTrace`, and
  nilpotents $x$ with $x^{2m}\ne 0$. The regular dimension is $2m(m+1)$.
* For the quasi-split unitary group of size $n+1$ over a quadratic extension,
  use the half field traces of the matrix traces of the twisted powers
  $u_j x^{j+1}$ for $0\le j\le n$, with $u_j$ given by `unitaryPowerWeight`.
  Use `UnitaryRegular.lieTrace` and nilpotents $x$ with $x^n\ne 0$.
  The regular dimension is $(n+1)n$.

In each case `MatrixDiscriminantData` gives continuity and conjugation
invariance of the invariant map $\chi$. It supplies the commutator maps
$d_y=[y,-]$ and a single family of linear maps $C_y:F^J\to Y$ before
choosing any measures or orbital data. At the indicated nilpotents $x$,
$C_x$ identifies $F^J$ with the Lie centralizer of $x$.

For a unitary additive character $\psi$ and a nonzero multiple $\beta$ of
the indicated form, take the self-dual measure $dy$, Haar measure $db$ on
the coordinates, group Haar measure, and a local exponential chart at zero.
Suppose the regular terms in a germ of the indicated dimension are orbital
integrals at such nilpotents $x_r$, and a nonempty row $X_j$ represents a
whole fiber of $\chi$. Require distinct orbits within each list. At each
$x_r$ assume a compact open additive subgroup $L$ with
$$
\{y:\psi(\beta(L,d_{x_r}y))=1\}=L+\ker d_{x_r}
$$
and `FrameMass` with nonzero ratio $dy(L)/db(C_{x_r}^{-1}L)$.

Fix a unit $s$ of the field with $|s|<1$. Whenever $x_r$ lies in the
closure of the conjugates of $s^{2l} X_j$ for $l\ge 0$, assume nonzero
$D_j=\det(d_{X_j}\bmod\ker d_{X_j})$, `SelfDualMass` with factor one
at $X_j$, and weight $\Delta_r\sqrt{|D_j|_F}$ for the residue-normalized
absolute value. The conclusion is `OrbitRow.RegularSlices` for this row,
germ, $s$ and $\Delta$. The fiber description and these measure and weight
conditions remain inputs.
