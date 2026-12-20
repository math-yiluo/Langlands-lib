# Whittaker normalization on a row of orbital integrals

`Langlands.Endoscopy.Tempered.WhittakerRayStatement` relates the quotient
integrals in `RegularRayStatement` to the numerical comparison of AGIKMS,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.3–5,
pp. 185–195. It applies to a row $A$ of orbital integrals on the source
space $V$ over a `PadicField` in `Type`. The additive character $\psi$ and
its self-dual measure $\mu$ are fixed throughout.

Take the three matrix trace pairings and Cartan lines of `ClassicalTriple`.
Assume a linear isometry of the endoscopic pairing with the sum of its two
matrix pairings. For each list $C$ of lines choose a `TorusAction` on a
finite-dimensional complex vector space. The epsilon field $e$ of the
supplied `Outer.WhittakerFactors` is the source `spectralTate` value divided
by the product of the two endoscopic ones.

For term $j$ fix a pair $(t_j,\delta_j)$ and a residual weight $w_j$.
Let $W_j$ be the Whittaker weight at this pair and $S_j$ the splitting
weight obtained by setting the epsilon field to one. Assume the weight of
$A$ is $w_j W_j$. The row $B$ is obtained by replacing the weight by
$w_j S_j$, with the same points, stabilizers and quotient measures.
For a character germ $D$, a scalar $s\in F^\times$ and a regular index
$r_0$, assume `B.RegularSlices D s Λ` and $\Lambda(r_0)=1$. This is the
local input on the splitting side. It includes the isolating compact open
patches and their normalized quotient volumes.

Set $\Lambda'(r)=e\Lambda(r)$. The statement gives `A.RegularSlices D s Λ'`
and equality of the Whittaker ray distribution with $e$ times the splitting
ray distribution at every step. For some term $j$ it constructs auxiliary
`WeilData` satisfying both numerical `Kottwitz` identities, with Whittaker
and opposite factors $W_j,S_j$. It gives
$$
 \Lambda'(r_0)=\frac{W_j}{S_j},\qquad
 \operatorname{fourierTransferFactor}(\psi,\beta,\beta')\,\Lambda'(r_0)=1.
$$

The last conclusion applies under the additional hypotheses of
`RegularRayStatement`. The acting group is nonarchimedean, locally compact
and sigma-compact, acting continuously and commuting with scalar dilation.
The regular indices form a finite type. The powers $s^{2n}$ approach zero
and the dilation radius has norm less than one. For a continuous invariant
map to a finite coordinate space, the fiber through zero satisfies
`FiniteCone`. The regular and lower distributions
are square homogeneous in their respective dimensions. Then for every
Schwartz–Bruhat test $\varphi$ the Whittaker ray integrals tend to
$\sum_r\Lambda'(r) D.\mathrm{regular}(r)(\varphi)$.

The statement transports a given splitting calibration. It does not
establish the local volume calculation, identify a pair as related, or
derive the spectral epsilon convention from a choice of endoscopic datum.
