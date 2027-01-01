# A positive test on the split component and its regular germ

`PGL2GermStatement` is a local analytic assertion for the involution in
`PGL2Involution`. The sources for the normalization are Mœglin–Waldspurger,
vol. 1, I.2.4 (p. 34), I.4.4 and I.4.7–9 (pp. 81–82, 85–90), and vol. 2,
VI.1.1 (pp. 592–593), VII.1.11 (pp. 770–772), VII.3.2 (pp. 788–789).
The test and chart below are specific to this example.

## Measures and the assertion

Write $k=\mathbb R$ or $\mathbb Q_p$, $M=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$,
$E=k[M]$ and $A_t=tI+M$. Put $T=E^\times/k^\times$. The full centralizer
upstairs is $E^\times$, the inverse image of $T$. Thus `LocalChart` uses the
bijection
$$Q=E^\times\backslash\mathrm{GL}_2(k)\longrightarrow T\backslash\mathrm{PGL}_2(k).$$
With quotient topologies the map is a homeomorphism by the two open quotient
maps. Only the bijection on representatives is required in `LocalChart`.
The chart at $M$ reads $t=a/b$ on $aI+bM$ with $b\ne 0$ and has section $A_t$.
`LocalChart` specifies the neighbourhood property upstairs and membership of
this section in $E^\times$ near zero.

Take any scalar Haar $dc$ and any Borel measure $\nu$ on $Q$ positive on
nonempty opens and finite on compact sets. In the application use the common
quotient measure, with the same $dc$ divided out of both group and torus.
`LocalGerm` asks for a nonnegative compactly supported lift $\varphi$ positive
at $M$, its scalar integral $f([g])=\int\varphi(cg)\,dc$, with compact support
modulo scalars, and a real function $J$. Both tests are smooth on invertible
matrices at infinity and locally constant there at finite places. In particular
$f([M])>0$. At infinity these are tests on the split group extended by zero on
other real components of the K-space. The assertion itself only uses the split
group. Real tests can be included in complex-valued tests.

For all $t$ near zero, including zero, the assertion requires independence
of the conjugated lift from the coset representative and the integrable formulas
$$J(t)=\int_Q f([g^{-1}A_tg])\,d\nu(g)
=\int_{k^\times}\int_Q\varphi(cg^{-1}A_tg)\,d\nu(g)\,dc.$$
There is no quotient by the reflection. The root eigenvalues are the ratios
of the two eigenvalues of $A_t$ in opposite orders, giving
$\det(1-\mathrm{Ad}(A_t)\mid\mathfrak g/\mathfrak t)=4/(1+t^2)$.
The required limits are $J(t)\to J(0)>0$ and
$D^{1/2}(t)J(t)\to |2|_kJ(0)$. On the punctured chart the field-point
assertion `PGL2InvolutionStatement` identifies one rational class in the stable
class and centralizer $T$. These are the local integrals needed for the neutral
regular germ. Identifying them with an abstract descent map and comparing global
coefficients are separate questions.

## Construction behind the assertion

For a matrix $\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$
with $c\ne0$ put
$$x=(a-d)/(2c),\qquad y=b/c,\qquad z=(a+d)/(2c).$$
Use for $f$ a product of nonnegative compact bumps in $x,y,z$, equal to one
near $(0,-1,0)$, zero off this chart. Choose the closed product support small
enough that $z^2-x^2-y$ and $-x^2-y$ never vanish there. These are smooth bumps
or characteristic functions of compact open balls. The section $c=1$ gives
compact representatives. Multiply the pullback by a compact scalar bump in $c$
positive at one and of integral one to obtain $\varphi$. The compact supports in
the two charts justify extension by zero. Multiplicative invariance gives the
specified scalar integral.

On $g^{-1}A_tg=tI+Y$, the equations are $Y^2=-I$, $1/c^2=-x^2-y$ and $z=t/c$.
On the first two bump supports $|c|$ is bounded above and away from zero. Then
$Y$ ranges in a compact set with lower left entry nonzero. Indeed its entries
are $xc,yc,c,-xc$ in row order. The matrix with columns $e_1,Ye_1$ has
determinant $c$ and conjugates $M$ to $Y$, giving by inversion a continuous
choice of representative there. Hence the orbital supports lie in a common
compact subset of $Q$. The scalar bump likewise restricts the scalar variable
to a common compact set. This gives integrability and allows Fubini. The $z$
bump is one for sufficiently small $t$ uniformly on these supports, giving even
local constancy of $J$ at zero for this choice. Positivity follows on an open
neighbourhood of the identity coset. This construction explains why the
statement can require a positive value without positing a nonzero orbital
integral as input.
