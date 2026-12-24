# The two parameter comparisons on a prime fibre

`ParameterFibreStatement` is a torus calculation for Kaletha, *Covers of
reductive groups and functoriality*, arXiv:2209.14357v2, Proposition 4.5.1
and Remark 4.5.2, pp. 65–68. It isolates how the ordinary character on the
auxiliary torus changes the comparison with the classical prime value.

Let $R$ and $X$ be double covers obtained from the universal torus extension
by the characters representing $t_R$ and $t_X$. Let $P:S_1\to S$ have kernel
$Z$. Use natural ordinary torus correspondences $L,J$, bounded cochain lifts
on both sides, `TorusCoverAt` on $S$, and `TorusComparisonAt` for the given
auxiliary cochain $u'$ and kernel character $\lambda$. The general relative
character and Weil evaluation statements are premises.

For every correction $u_0$ of $t_X$ there is an auxiliary correction $u_1$
with values $u'$ and an ordinary cocycle $b=u'/f^*u_0$. The two corrections
give unique genuine characters $\mu$ on $X$ and $\mu_1$ on its pullback
along $P$. Take root and relative parameters $r,k$ for $t_R,t_R/t_X$ and
an ordinary cocycle $a$ cohomologous to $ku_0/r$. The corresponding root
and relative characters $\chi,I$ also exist uniquely.

Assume a root extension $E$ with `PrimeFibreLaw` at $t$ for the pinning
function, the character $\theta$, the ordinary character $La$ and the
classical value $\Delta$. Identify $R$ with $E$ by an isomorphism $e$ over
$S$ preserving signs, and suppose $\chi=\theta\circ e$. Under these
identifications `ComparedFibre` asserts that the cover prime factor $d_X$
computed with $I$ and the transported pinning function satisfies
`IsPrimeOnTorus`, and $\mu_1$ is a comparing character. With $\nu=Jb$,
$$
 \nu|_Z=\lambda^{-1},\qquad
 \mu_1(x,y)=\mu(x)\nu(y)\quad (x,y)\in X\times_S S_1.
$$
On the fibre over $t$ both comparisons hold,
$$
 \Delta=d_X(x)\mu(x),\qquad
 \Delta\nu(y)=d_X(x)\mu_1(x,y).
$$
The character factorization is global. It comes from factoring the
auxiliary ordinary parameter as $f^*(ku_0/r)b$ and applying naturality.
The statement leaves the geometric identification $e$, the equality for
$\chi$, and the ordinary parameter agreement to the application.
