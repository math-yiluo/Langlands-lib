# Equivariance of the scaled tests

The module proves `Langlands.Endoscopy.Generic.GermSymmetryStatement` as
`Langlands.Endoscopy.Generic.germSymmetry`, and exposes the chart step as
the separate theorem `GermModel.Scaled.pullback_eq`. The statement and its
place in Appendix D.3 of AGIKMS (arXiv:2410.13504v3) are described in
`Langlands.Endoscopy.Generic.GermSymmetry`.

Fix a germ model $A$ with chart $e$, a topological group automorphism $c$,
and the continuous linear automorphism $E$ supplied by `A.Symmetry c`. The
action on Lie algebra tests is pullback by $E^{-1}$,
$\tau f = f\circ E^{-1}$, viewed as a complex linear map. The three
conditions of `OuterCompatible` for `A.expansion t C` are proved as follows,
for every `t` and every `C` with `A.Scaled t C`.

## Charts: `GermModel.Scaled.pullback_eq`

Assume $E^{-1}(e^{-1}x)=e^{-1}(c^{-1}x)$ near the identity. Let $V$ be the
set of $x$ in the target of $e$ with $c^{-1}x$ also in the target and with
this identity at $x$. It is a neighbourhood of $1$, since the target is open
and contains $e(0)=1$, the identity holds near $1$, and $c^{-1}$ is
continuous with $c^{-1}(1)=1$. Its preimage $W=\{x : c\,x\in V\}$ under $c$
is a neighbourhood of $1$ as well. By `A.Scaled t C`, for all large $n$
both $C_n(\tau f)$ and $C_n f$ are the chart transports of the regular
dilations of $\tau f$ and $f$, and their supports lie in $V$ and in $W$
respectively. So both $C_n(\tau f)$ and $C_n f\circ c^{-1}$
vanish off $V$. At $x\in V$ the chart formula gives the same dilation
prefactor on both sides, and the arguments agree because $E^{-1}$ is linear,
so it commutes with the scalar $(t_n^2)^{-1}$, and
$E^{-1}(e^{-1}x)=e^{-1}(c^{-1}x)$. Hence $C_n(\tau f)=C_n f\circ c^{-1}$ for
all large $n$, which is the chart condition.

## Fourier transform

The private lemma `isometryHaar` shows that $E$ preserves every additive
Haar measure. This is the determinant argument used for unit conjugation in
`Langlands.HarmonicAnalysis.UnitConjugation.PairingHaar`, repeated for an
arbitrary linear isometry. The form $\beta$ identifies the space with its
dual, and under this identification the dual map of $E$ composed with $E$
is the identity, because $\beta(Ex,Ey)=\beta(x,y)$. Taking determinants
gives $(\det E)^2=1$. The Haar modulus `distribHaarChar` of $\det E$ is a
nonnegative real number whose square is one, so it equals one, and
`map_linearEquiv_addHaar` gives preservation of the chosen measure.

The Fourier transform of the germ model is
$\hat f(y)=\int\psi(\beta(y,x))f(x)\,dx$. The change of variables
$x=Ex'$ in the integral defining $\widehat{\tau f}(y)$, together with
$\beta(y,Ex')=\beta(E^{-1}y,x')$, gives
$\widehat{\tau f}(y)=\hat f(E^{-1}y)=(\tau\hat f)(y)$.

## Regular distributions

The invariance of each regular orbital distribution under $\tau$ is exactly
the third condition of `A.Symmetry c`.
