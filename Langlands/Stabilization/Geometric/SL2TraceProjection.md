# A trace projection for the two unipotent translates of split \(SL_2\)

`SL2TraceProjectionStatement` gives a local separation argument for the
central sums in James Arthur, *A stable trace formula III. Proof of the main
theorems* (`arthur-stable-trace-formula-III`), §2 pp. 15–18 and §9
pp. 129–131. We specialize to split $SL_2$ with trivial central data
and derive a projector on the test space at a finite place.

## Statement

Let $F$ be a normed field of characteristic zero with ultrametric distance
and $G=SL_2(F)$. On the space of compactly supported, locally constant
complex functions on $G$, there is an idempotent linear map
$$
 (P f)(x) = \mathbf{1}_{\{\lVert\operatorname{tr}(x)-2\rVert
                         <\lVert4\rVert\}}\,f(x).
$$
For every distribution $T$ supported on $\operatorname{tr}^{-1}(t)$,
$T\circ P$ equals $T$ if $\lVert t-2\rVert<\lVert4\rVert$, and is zero
otherwise. Support on a set means annihilating all tests vanishing there,
as in `Langlands.HarmonicAnalysis.Distribution.supportedOn`.

Set $U_+=\{x:x-I\text{ is nilpotent}\}$ and
$U_-=\{x:x+I\text{ is nilpotent}\}=-U_+$. Let $D$ and $E$ be distributions
supported on $U_+$ and $U_-$ respectively. Then $D\circ P=D$ and
$E\circ P=0$. Fix any subset $U$ of $G$ and any collection $B$ of
distributions, each supported on a single trace fibre that may depend
on the distribution. Restrict the tests by
$$
 \operatorname{tsupp}(f)\subseteq U,\qquad T(f)=0\quad(T\in B).
$$
If $D+E$ vanishes on these tests, both $D$ and $E$ vanish on them.

## How the separation works

An ultrametric open ball is also closed. Its inverse image by the
continuous trace map therefore has locally constant indicator, and
multiplication by this indicator can only shrink the support. The
indicator is constant on each trace fibre. Nilpotent matrices have trace
zero over $F$, so $U_+$ and $U_-$ have traces $2$ and $-2$. The strict
inequality in the ball excludes $-2$ even at a place over $2$, where the
radius is less than one. Thus $P$ preserves the restricted tests, and
evaluating $D+E$ on $Pf$ recovers $D(f)$.

This permits imposing orbital vanishing conditions whenever each
functional involved is carried by a trace fibre. For example, trace is
constant on a stable conjugacy class by invariance under conjugation over
an algebraic closure. Application to (9.3) or (9.4) still requires
identifying the supports of the local distributions, passing to the
global test space, and proving the relevant independence of coefficients.
