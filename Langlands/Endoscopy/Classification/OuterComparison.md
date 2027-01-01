# Moving determinants at the outer line cut

`OuterLine.OuterComparisonStatement` uses the matrices of
[OrderedOuterLine](OrderedOuterLine.md) in characteristic zero. This is a
proper line Levi in split dimension four. Write $g(a,u)$ for `point a u`.
It has determinant $-1$. The outside component acts on the Lie algebra
of the identity component. The diagonal coordinates of `tangent` are
$(h,d,-d,-h)$, with four further coordinates $x,y,z,t$. The statement
identifies the full space cut out by $X^tJ+JX=0$ and computes conjugation
by $g(a,u)$ on this space.

For the split degree-three and degree-one orthogonal summands the ordered
classical factors have types $\mathrm{Sp}_2$ and $\mathrm{Sp}_0$. See
AGIKMS, arXiv:2410.13504v3, §1.6, p. 22 for the ordering and component
convention. Use the first torus coordinate $a$ on the plane and the
trivial second factor. `target` is $\operatorname{diag}(a,a^{-1})$.
Conjugation on traceless matrices scales the off-diagonal coordinates
by $a^2,a^{-2}$. Thus the target moving determinant for $a^2\ne 1$ is
$$D=(1-a^2)(1-a^{-2}).$$
The source fixes $h$, negates $d$ and acts on the remaining pairs by
$$\begin{pmatrix}0&a/u\\au&0\end{pmatrix},\qquad
  \begin{pmatrix}0&u/a\\1/(au)&0\end{pmatrix}.$$
`sourceDet` multiplies the determinant of $1-\mathrm{Ad}$ on each of
these two blocks by the displacement on $d$. It equals $2D$. This
recovers the two off-Levi determinants of
[OrderedOuterJacobian](OrderedOuterJacobian.md) and keeps the toral
factor $2$ which also occurs on the Levi. The target Levi is toral with
moving determinant one. The square-root ratio is $\sqrt{|2|}$ for every
real absolute value, including the residue-normalized one in the
[orbital normalization](../SimultaneousTransfer/AlgebraicOrbit.md).

For $a^2\ne 1$ the determinant-one isometries commuting with $g(a,u)$
are exactly `torus z r` with $r^2=1$. Hence the same middle $\mu_2$ occurs
in the full stabilizer inside the identity group at both levels. The
[measured coefficients](OrderedCoefficients.md) take the full quotient.
A further division by two would count this index twice.

## Ordered coefficients in split character coordinates

The last part tests the scalar convention of
[OrderedCalibration](OrderedCalibration.md). Take a character $\rho$
on the two split coordinates, trivial on $(1,r^2)$, and reduced values
$G=c_G\rho$, $L=c_L\rho$, with arbitrary initial units. This model permits
the middle square-class character of the
[inversion twist](../SimultaneousTransfer/Inversion.md). It is a calculation
with a given character. It does not identify the character of a particular
pinned datum or construct the norm map, measures or matching chart.

Calibrate at any $(b,v)$ by $A=G(b,v)/L(b,v)$. The normalized source
coefficients are $k_G G$ and $k_L A L$, where $k_G,k_L$ are arbitrary
nonzero row multipliers. The ordered target coefficients are $k_G,k_L$.
In restriction the common scalar is $k_L/k_G$. At the translate
$(z^n a,r^2u)$ the ambient-from-Levi multiplier is $k_G/k_L$ on the
ordered product and $\rho(z,1)^n k_G/k_L$ on the source. Both computations
use the same $A$. These are character identities on the torus. To read
them as regular orbital formulas impose regularity on every ambient
parameter used, including $z^n a$ in the translated formula.
