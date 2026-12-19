# Continuation of the SL₂ Jacquet integral by unipotent differences

`Langlands.Endoscopy.SL2.jacquet` proves
[`JacquetStatement`](SL2Jacquet.md) for every nonarchimedean local field $F$,
quasicharacter $\chi$, unitary additive character $\psi$ and additive Haar
measure $dx$. The reduction is
`jacquetStatement_of_familyStatement`, which derives `JacquetStatement F χ ψ μ`
from [`FamilyStatement F χ`](SL2Family.md); `jacquet` supplies the latter
from its proof `Langlands.Endoscopy.SL2.family` in
[`SL2FamilyProof`](SL2FamilyProof.md).

Notation: $n(t)$ is `sl2Upper t`, $u(b)=w^{-1}n(b)$ is `chart b`,
$D_tf(g)=f(g)-f(gn(t))$ is `difference t f`,
$\Omega(f)=\int_F f(u(b))\psi(-b)\,db$ is `omega`, and
$\Omega^{\rm st}(f)=\Omega(D_{t_0}f)/(1-\psi(t_0))$ is `stableOmega`, where
$t_0$ is the shift chosen in `exists_shift`, with $\psi(t_0)\ne1$.

## Group identities

`sl2Upper_add` gives $n(b+t)=n(b)n(t)$. Consequently the differences commute
(`difference_difference`), commute with right translation by $n(u)$
(`difference_translate`), and are linear (`difference_add`,
`difference_smul`). Two identities are imported:
`chart_mul_upper` ($u(b)n(t)=u(b+t)$, from
[`SL2FamilyProof`](SL2FamilyProof.md)) and `test_chart`
($f_\varphi(u(b))=\varphi(b)$ for the chart test $f_\varphi$ = `test χ s φ`,
from [`SL2TestModel`](SL2TestModel.md)).

## Sections

[`SL2ContinuationProof`](SL2ContinuationProof.md) gives `IsSection.sub`,
`IsSection.translate` and `IsFamily.sub`. For a section $f$ of the normalized
induction (`IsSection χ s f`):

- differences and right translates are sections (`IsSection.sub`,
  `IsSection.translate`, `IsSection.difference`), since the induced space is a
  subspace stable under right translation;
- $f(n(t)g)=f(g)$ (`IsSection.upper_mul`): $n(t)$ lies in the upper Borel with
  first diagonal entry $1$, so both the half modulus and the inducing character
  are trivial on it;
- hence $D_tf(1)=f(1)-f(n(t))=0$ (`difference_one`);
- $f$ is locally constant (`IsSection.isLocallyConstant`), being invariant
  under right translation by an open subgroup, so $b\mapsto f(u(b))$ is
  continuous (`IsSection.continuous_chart`).

The first part of `FamilyStatement` says that a section vanishing at $1$ is a
chart test. Applied to $D_tf$ it gives a Schwartz–Bruhat function $\varphi$
with $D_tf=f_\varphi$ and $D_tf(u(b))=\varphi(b)$ (`exists_difference_chart`).
In particular $b\mapsto D_tf(u(b))\psi(-b)$ is integrable
(`integrable_difference`, from `integrable_jacquet_chart`).

## Vanishing of the Fourier transform near zero

Here $\varphi(b)=g(b)-g(b+t)$ with $g(b)=f(u(b))$ continuous.
`exists_valuation_le_of_isCompact` puts any compact set in a closed ball
$\{|x|\le\gamma\}$: cover it by finitely many open balls of radius $1$ and
bound the centres. Choose such a ball $S$ containing the support of $\varphi$
and $t$. By the ultrametric inequality $b+t\in S\iff b\in S$, so
$\varphi=\mathbf 1_Sg-\mathbf 1_Sg(\cdot+t)$. The function $\mathbf 1_Sg$ is
integrable since $S$ is compact (`IsNonarchimedeanLocalField.isCompact_closedBall`),
and translation invariance of Haar measure gives $\int\varphi=0$
(`integral_sub_translate_eq_zero`).

For a self-dual pair, `scalarFourierClosure` shows that the Fourier transform
$\widehat\varphi$ is again Schwartz–Bruhat; it is locally constant with
compact support and $\widehat\varphi(0)=\int\varphi=0$, so it vanishes near
$0$ (`supportedAway_of_integral_eq_zero`). With the previous paragraph this is
the first conjunct, `supportedAway_difference`.

## The difference laws

The substitution $b\mapsto b+t$ and $\psi(-b)=\psi(t)\psi(-(b+t))$ give, for
every $h$,

$$
\Omega(h(\,\cdot\,n(t)))=\psi(t)\,\Omega(h)
$$

(`omega_translate`), using that a Bochner integral is invariant under
translation and commutes with constant factors without any integrability
hypothesis. When $b\mapsto h(u(b))\psi(-b)$ is integrable, subtracting gives
$\Omega(D_th)=(1-\psi(t))\Omega(h)$ (`omega_difference`).

- Every shift (`omega_difference_eq`). Apply `omega_difference` to
  $D_{t_0}f$ with shift $t$ and to $D_tf$ with shift $t_0$; both are
  integrable on the chart. Since $D_tD_{t_0}f=D_{t_0}D_tf$,
  $(1-\psi(t))\Omega(D_{t_0}f)=(1-\psi(t_0))\Omega(D_tf)$, which is
  $\Omega(D_tf)=(1-\psi(t))\Omega^{\rm st}(f)$.
- Agreement with the convergent integral (`stableOmega_eq_omega`):
  `omega_difference` with shift $t_0$ and cancellation of
  $1-\psi(t_0)\ne0$ (`one_sub_shift_ne_zero`).
- Equivariance (`stableOmega_translate`): `difference_translate` and
  `omega_translate`.

## The functional on each induced space

The map $v\mapsto\Omega^{\rm st}(v)$ on `Sections χ s` is linear: additivity
uses `difference_add` and additivity of $\Omega$ on the integrable chart
functions of the two differences (`omega_add`), homogeneity uses
`omega_smul`. It is nonzero: for the test $\varphi_0$ = `unitTest`, whose
Fourier transform is the indicator of the units of valuation $1$, the second
part of `FamilyStatement` makes $f_{\varphi_0}$ a section, and
`stableOmega_test_unitTest` computes

$$
\Omega^{\rm st}(f_{\varphi_0})=\Omega(f_{\varphi_0})
=\int\psi(-b)\varphi_0(b)\,db=\widehat{\varphi_0}(-1)=1 .
$$

## Analytic families

For a family $f$ (`IsFamily`), the fourth part of `FamilyStatement` makes
$s\mapsto f_s(\,\cdot\,n(t))$ a family, so $s\mapsto D_tf_s$ is one
(`IsFamily.sub`, with the intersection of the two open stabilizers;
`IsFamily.difference`). It vanishes at $1$, and the last part of
`FamilyStatement` expands its chart function as
$\sum_i a_i(s)\varphi_i(b)$ with entire $a_i$ and fixed tests $\varphi_i$.
Hence $\Omega(D_tf_s)=\sum_i a_i(s)\int\varphi_i(b)\psi(-b)\,db$ is entire
(`analyticOnNhd_omega_difference`), and so is
$\Omega^{\rm st}(f_s)$ (`analyticOnNhd_stableOmega`).

## Source and scope

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.8.1,
p. 27 and §2.7, p. 58, where the Jacquet functional is the holomorphic
continuation of the integral. The difference construction is the rank-one
argument described in [`SL2Jacquet`](SL2Jacquet.md); the proof above follows
it, with the vanishing of $\int\varphi$ obtained by translation inside a
large compact ball.
