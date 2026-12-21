# Parabolic vanishing at singular supports

`Langlands.Stabilization.Ordinary.Local.ParabolicTransferStatement` gives
a criterion for the parabolic vanishing used in the stable sum (3.5),
Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
printed pp. 27–28, 34–36 (`arthur-stable-trace-formula-III`, SHA-256
`47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`).
It derives the passage from the ordinary parabolic labels on p. 28 to
induced endoscopic evaluations on p. 36 from regular matching and an
ordinary spanning hypothesis. It concerns the unweighted evaluations
in that part of the top sum.

## Induction

Let $H$ be the ambient test space. Use the ordinary Levi test quotient
$A.Q$ and an auxiliary stable quotient $B.Q$ with the local duals of
[OrbitalGerm](../../../Endoscopy/Weighted/OrbitalGerm.md) for filters
$F,G$ on regular arguments. Use $C:H\to A.Q$ for the ordinary constant
term, $U:H\to B.Q$ for the auxiliary constant term after transfer.
Induction of distributions means precomposition with these maps.
`MatchesNear` requires that for every $f\in H$ and sufficiently close
matching arguments $y$,

$$
 B_y(U f)=\sum_{i\in\operatorname{supp}m(y,-)} m(y,i) A_i(C f).
$$

All coefficients use the same measures, normalized orbital evaluations
and auxiliary lifts as the regular Levi matching rows. In particular,
there is no change of Haar coordinates in taking the transpose.

Assume `RowsNear`, so the row supports eventually lie in each prescribed
source neighbourhood, and `Detects`, so vanishing on these regular
arguments suffices for the stable local quotient. Then
`SingularInductionStatement` asserts

$$
 U^\vee D_B(G)\subseteq C^\vee D_A(F),
 \qquad D_A(F)=\operatorname{geometricAt}(A,F).
$$

If a Levi test transfer $T$ realizing $m$ is given, the inducing
ordinary distribution can be specified. For every $\delta\in D_B(G)$,
$T^\vee\delta\in D_A(F)$ and $U^\vee\delta=C^\vee T^\vee\delta$.
No finite dimension of the local quotients is needed.

## Restricted tests

For `ParabolicVanishingStatement` take a family of ordinary constant
terms $C_p$, with filters $F(z,p)$ for the supports over a central
translate $z$. `SpansInduced` says that at each $z$ the span of the
selected orbital distributions `orb z r` equals the sum of the images
$C_p^\vee D_{A_p}(F(z,p))$. For $H^0$ the selected labels are
$R_{\mathrm{unip,par}}$ and the $p$ range over the proper Levi data.
This condition concerns only ordinary distributions. It is the span
version of the compatibility of the ordinary basis with induction
required in this use of pp. 27–28.

The theorem identifies [`localZero`](../TestRestrictions.md) with the
space of tests for which all $C_p f$ vanish as orbital germs at the given
supports. It then gives $\delta(U f)=0$ for any singular distribution on
an auxiliary Levi satisfying the induction hypotheses above. This applies
to a parabolic endoscopic label when its evaluation is realized by such
induction, and by linearity to their finite combinations. For the full
set of ordinary labels the same kernel criterion uses `localDoubleZero`.
The theorem does not construct the labels or prove the spanning,
matching, or geometric support hypotheses. It does not use the weighted
local theorem at the ambient group.
