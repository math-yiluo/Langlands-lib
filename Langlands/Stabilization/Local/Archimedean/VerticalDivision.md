# Removing affine factors from a vertical strip estimate

`VerticalDivisionStatement` is an analytic lemma derived for the passage to
the sum in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, IX.8.3 (2), printed p. 1117. The terminology for decay and
the affine equations of the possible poles come from IX.5.2 (3)–(4),
p. 1066. When poles cancel in a sum, the sum can be holomorphic on tubes on
which separate estimates for the summands require clearing denominators.
The lemma recovers the estimate on any such open tube from an estimate after
multiplication by a polynomial in the affine factors.

Let $V$ be a complex normed space and $r:V\to E$ a continuous additive map
into a locally compact normed additive group. The intended map is the real
part of the complex spectral parameter. For open $U\subset E$,
`RapidOnTubes r U F` requires that for every compact $K\subset U$ and every
natural $N$ there be a constant $C$ with
$$
 (1+\|z\|)^N |F(z)|\le C \qquad(r(z)\in K).
$$
In the application $r(z)\in K$ gives the strip $K+iE$. This is the usual
rapid decay there since the real part is bounded.

Let $P$ be a finite product of `TubeFactor` values $\ell(z)+c$ with
$\ell$ continuous complex linear and nonzero. The list `tubeProduct` allows
multiplicity and gives one for the empty list. If $F$ is analytic at every
point with $r(z)\in U$ and $PF$ is rapidly decreasing in these strips, so is
$F$. The statement uses no normalization of $\ell$ and requires no global
bound on the polar sets of a meromorphic function.
