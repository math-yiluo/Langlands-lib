# Whittaker normalization of the germ comparison

`Langlands.Endoscopy.Generic.calibratedGerms` proves
`CalibratedGermsStatement`. The product to evaluate is the one in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
[Appendix D.3, pp. 185–188](https://arxiv.org/abs/2410.13504v3),
Lemmas D.3.1 and D.3.2. Here the splitting slices, the spectral formula
for the epsilon factor and the simultaneous square shifts are hypotheses.

Write $\epsilon$ for the epsilon factor in the Whittaker weights and set
$\Lambda'(a)=\epsilon\Lambda(a)$. Apply `Tempered.whittakerRay` to the
source row $X(q_0)$ with the two models' forms, the classical trace data
and the fixed additive character and self-dual measure. The splitting
slices with $\Lambda(a_0)=1$ give regular slices of $X(q_0)$ with weights
$\Lambda'$. The same application gives Weil data satisfying both Kottwitz
identities and the two equalities

$$
\Lambda'(a_0)=\frac{\Delta_w}{\Delta_{\mathrm{opp}}}\cdot 1,
\qquad
\operatorname{fourierTransferFactor}(\psi,\beta_A,\beta_B)\,
\Lambda'(a_0)=1.
$$

Use the supplied Lie brackets on $A.Y$ and $B.Y$ to apply
`Tempered.discriminantRay`. For all sufficiently large $n$ the square
shifts by $c^n$ use the same index $q$ on both sides. Thus `CommonRay`
relates both dilated distributions to the rows at $q$ with a common
scalar.

Apply `germGeometry` with this common ray, the source slices just obtained,
the given target slices of weight one and the first equality above. Together
with the orbit, lattice, coset and chart hypotheses and the Kottwitz
identities, these give invariance of the regular orbital measures on both
sides and a comparison $D$ with dilations $(c^2)^n$ and relation
`LieMatches X Z`. Rewriting $D.A$, $D.B$, $D.r_0$ and $D.\Delta$ as
$A$, $B$, $a_0$ and $\Lambda'$ reduces the required sign to the second
equality.
