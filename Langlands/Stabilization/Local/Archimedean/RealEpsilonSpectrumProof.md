# The height spectrum of real epsilon

`realEpsilonSpectrum` proves [`RealEpsilonSpectrumStatement`](RealEpsilonSpectrum.md).
The decomposition comes from Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, IX.8.3 (2), p. 1117. The polar equations and
vertical strips are those of IX.5.2 (3)–(4), p. 1066. The proof uses the
spectral hypotheses of the statement, including the estimates **after
clearing denominators** for the two compact theta terms.

Fix the input $f$ and write $q$ for `D.correction h f`, $I$ for the ordinary
term `D.c ⊥ f` and $J$ for the endoscopic term `D.c' ⊥ f`. The definitions of
`RealKData.epsilon` and `RealKData.thetaDefect` give
$$
  \epsilon(f)=q-(J-I).
$$
The chosen correction satisfies `FullCompact` by the first clause of
`Correction`. Its spectral function is therefore entire and rapidly
decreasing in strips by the compact hypothesis. The empty list of factors
gives a `ClearedSpectrum` presentation with denominator one on the whole
space. We can now use subtraction twice.

## A common denominator on each tube

Write $p$ for `re`. Fix a compact set $K$ of real parts. Suppose two
spectral functions have presentations $H/P$ and $H'/P'$ over open
neighbourhoods $U,U'$ of $K$. Each presentation gives equality wherever
its denominator is nonzero. In `cleared_sub`, concatenate the lists of
factors and work over $U\cap U'$. Where $PP'\ne0$ the difference equals
$$
  \frac{P'H-PH'}{PP'}.
$$
Every factor still has linear part in `roots`. The products are entire by
`product_analytic`, hence the numerator is holomorphic on this tube.
The list can depend on $K$, in keeping with the warning on p. 1117 about
the possible number of polar hyperplanes.

For an affine factor $a(z)=\ell(z)+c$, the operator norm gives
$$
  |a(z)|\le (\|\ell\|+|c|)(1+\|z\|).
$$
On any compact substrip, a bound with weight $(1+\|z\|)^{N+1}$ for a
function thus supplies a bound with weight $(1+\|z\|)^N$ for its product
with $a$. Induction on the list (`rapid_product`) and the triangle inequality
(`rapid_sub`) give all the bounds for the new numerator.

## Schwartz heights and inversion

In `spectrum_sub`, subtract the Schwartz functions furnishing the two
axis restrictions. Their height coefficients subtract by linearity of
`SchwartzMap.fourierTransformCLM`, and analyticity at every axis point is
preserved. Applying this first to $J-I$ and then to $q-(J-I)$ gives a
spectral function $F$ and a Schwartz function $\varphi$ with
$F(\mathrm{axis}(t))=\varphi(t)$. By linearity of $Y_X$,
$$
  \psi(X)=(\mathcal F\varphi)(X)
   = Y_X(q)-(Y_X(J)-Y_X(I))=Y_X(\epsilon(f)).
$$
Here `heightCoefficient` uses the negative Fourier kernel. The Schwartz
Fourier transform gives $\psi$ in Schwartz space and Fourier inversion gives
$F(\mathrm{axis}(t))=(\mathcal F^{-1}\psi)(t)$ with the positive kernel.

## Decay across cancellations

For `cleared_rapid`, let $G$ be holomorphic on $p^{-1}(U)$ for $U$ open and
agree there with $F$ at every point where $F$ is analytic. Given compact
$K\subseteq U$, choose a presentation $H/P$ of $F$ over an open
neighbourhood $W$ of $K$. On $p^{-1}(U\cap W)$ we have
$$
  |P(z)G(z)|\le |H(z)|.
$$
Indeed, if $P(z)\ne0$, continuity of $p$ and $P$ keeps $p$ in $W$ and $P$
nonzero near $z$. Thus $F$ agrees locally with the analytic quotient $H/P$,
so $G(z)=F(z)$ and equality holds. If $P(z)=0$, the left side vanishes
regardless of the value assigned to $F(z)$.

The inequality transfers the weighted estimates from $H$ to $PG$ on
**every** compact substrip of the intersection. Apply the given
[`VerticalDivisionStatement`](VerticalDivisionProof.md) to the holomorphic
function $G$ there, then take the bound over $K$. This proves
`RegularTubeDecay` even if the original theta terms have poles that cancel.
