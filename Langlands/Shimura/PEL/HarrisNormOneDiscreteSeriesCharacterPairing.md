# Character pairings of normalized discrete-series coefficients

This module evaluates the pairing of a regular character with a normalized
diagonal inverse matrix coefficient of a discrete series on the Harris
norm-one group $G_1=\{|\nu|=1\}$. It assumes absolute integrability of the
product of the coefficient and the character.

## Containing a prescribed subspace

`HarrisNormOneLeftFiniteCharacterPairingContainingStatement` has the
hypotheses of `HarrisNormOneLeftFiniteCharacterPairingStatement`. Let $P$
have the inverse central character $\chi^{-1}$ and a regular character
function $\Theta$. Let $b:G\to\mathbf C$ be continuous, left
$K_\infty$-finite, smooth on $G_1$ and covariant under positive real
scalars by $\chi$. Assume that $b\Theta$ and $b$ times every
compact-finite forward diagonal coefficient are integrable on $G_1$. It
adds a finite-dimensional subspace $N$ of the compact-finite vectors. The
conclusion is a finite-dimensional compact-finite subspace $M\supseteq N$
with an orthonormal basis $(e_i)$ such that
$$\int_{G_1} b\,\Theta\,d\mu=\sum_i\int_{G_1} b(g)\,
\langle e_i,P(g)e_i\rangle\,d\mu(g).$$

The proof of `harrisNormOneLeftFiniteCharacterPairingContaining` follows
`harrisNormOneLeftFiniteCharacterPairing` and makes one change. The smooth
compactly supported cutoffs `harrisNormOneLeftInvariantCutoff` on $G_1$
are invariant under left multiplication by normalized $K_\infty$. Each
cutoff times $b$ extends to a test function. By
`harrisLeftInvariantCutoffImage` the integrated operators of all these
tests have images in one finite-dimensional compact-finite subspace $M_0$.
The proof takes $M=M_0+N$. The images still lie in $M$, and
`harrisNormOneCoefficientCutoffPairing` gives the formula by finite trace
compression and dominated convergence. The two private lemmas that
construct the cutoff tests repeat the corresponding private lemmas of
`HarrisNormOneLeftFiniteCharacterPairing`.

## The discrete-series pairing

Let $P_0$ be an essentially discrete series with central character
$\chi^{-1}$. Let $v$ be a unit compact-finite vector with
$g\mapsto\langle v,P_0(g^{-1})v\rangle$ smooth on $G_1$. Write
$a_x(g)=\langle v,P_0(g^{-1})x\rangle$ and let $d$ satisfy
$d\langle a_x,a_y\rangle_{L^2(G_1)}=\langle x,y\rangle$ for all $x,y$. Put
$b(g)=d\,a_v(g)$. `HarrisNormOneDiscreteSeriesCharacterPairingStatement`
concerns every essentially discrete series $P$ with central character
$\chi^{-1}$ and every regular character function $\Theta$ of $P$. It
asserts that if $b\Theta$ is integrable on $G_1$, then
$$\int_{G_1} b\,\Theta\,d\mu=\begin{cases}1,&P\simeq P_0,\\
0,&P\not\simeq P_0.\end{cases}$$

The proof of `harrisNormOneDiscreteSeriesCharacterPairing` first checks
the hypotheses on $b$ as a function on the full group $G$. Joint
continuity of the action gives continuity. Left finiteness is
`RealRepresentation.isLeftCompactFinite_inverseCoefficient`. Smoothness
on $G_1$ is the hypothesis on $v$ multiplied by $d$. For the covariance,
$P_0(r^{-1})v=\chi(r)v$ for positive real scalars $r$, so
$b(rg)=\chi(r)b(g)$.

If $P\simeq P_0$, then `RealRepresentation.IsEquivalent.hasTrace_iff`
shows that $\Theta$ is also a regular character function of $P_0$. The
containing pairing, applied to $P_0$ with $N=\mathbf C v$, gives a
compact-finite $M\ni v$ with an orthonormal basis $(e_i)$. By
`harrisNormOneDiscreteSeriesOrthogonality`, each product
$b(g)\langle x,P_0(g)x\rangle$ with compact-finite $x$ is integrable with
integral $|\langle v,x\rangle|^2$. Hence the sum equals
$\sum_i|\langle v,e_i\rangle|^2=\|v\|^2=1$ by Parseval's identity in $M$.

If $P\not\simeq P_0$, the same orthogonality theorem shows that each
product of $b$ with a compact-finite forward diagonal of $P$ is
integrable with integral zero. Then `harrisNormOneLeftFiniteCharacterPairing`
writes $\int b\Theta$ as a finite sum of such integrals, which is zero.

## Existence of the coefficient

`HarrisNormOneDiscreteSeriesCoefficientCharacterPairingStatement`
asserts the following for every essentially discrete series $P_0$ with
central character $\chi^{-1}$. There are a unit compact-finite vector $x$
and $d>0$ such that $b(g)=d\langle x,P_0(g^{-1})x\rangle$ is smooth on
$G_1$ and has the pairings above with every essentially discrete series of
central character $\chi^{-1}$ and integrable $b\Theta$. The vector comes
from `harrisNormOneSmoothFiniteVector`. The constant $d$ comes from
`harrisNormOneUnitVectorCoefficientNormalization`.

The statements cover discrete series only and keep the integrability of
$b\Theta$ as a hypothesis. They say nothing about tempered representations
that are not discrete series.

The computation is the Schur orthogonality relation for square-integrable
representations. In the proof of Lemma 3.1 of Kottwitz, *On the λ-adic
representations associated to some simple Shimura varieties*, Invent.
Math. 108 (1992), p. 659, a pseudo-coefficient is replaced by a normalized
matrix coefficient of the discrete series. This module computes the
character pairings of such a coefficient.
