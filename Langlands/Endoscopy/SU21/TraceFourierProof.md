# Proof of the two-field Fourier identity before Tate's equation

`Langlands.Endoscopy.SU21.traceFourier` proves
[TraceFourierStatement](TraceFourier.md): for a quadratic extension $E/F$ of
finite extensions of $\mathbf Q_p$, self-dual measures $dx,dy,dz$ on
$F,E_0,E$, a unitary character $\chi$ of $E^\times$ with restriction
$\chi_0$ to $F^\times$, $0<\Re s<1/2$ and Schwartz–Bruhat functions $\phi$
on $F$ and $\varphi$ on $E$,
$$
|2|_E^{1/2} Z_F(2s,\chi_0,\phi) A(s,\chi) Z_E(1-s,\chi^{-1},\widehat\varphi)
 =\chi(2)|2|_E^s Z_E(s,\chi,\varphi) Z_F(1-2s,\chi_0^{-1},\widehat\phi).
$$

The computation is the one in the proof of Lemma 2.7.2 of Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §2.7,
printed p. 57 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`; in
`2410.13504.tex` of `agikms-2410-13504-v3`, lines 4024–4047). The source
exchanges a triple integral over $(x,z,w)\in F\times E\times E$ in one line.
The Lean proof instead makes every exchange for an absolutely convergent
double integral, and it applies the two Fourier inversions with $z$ fixed.
No cutoff or limiting argument is needed.

## Inputs

The proof uses the following results from the Library.

- `traceMeasure` proves [TraceMeasureStatement](TraceMeasure.md). For
  $\delta\in E_0\smallsetminus\{0\}$ it gives
  $dy=|\delta|_E^{1/2}\,(x\mapsto x\delta)_*dx$. It also gives
  $dz=|2|_E^{1/2}\,\sigma_*(dx\times dy)$ for $\sigma(x,y)=x+y$
  (`traceSum`). A nonzero $\delta$
  comes from `SU3Root.exists_ne_zero_add_conjugation_eq_zero`. The
  character `TF.traceCharacter TE ψ` of the statement equals
  `ψ.tracePullback` by definition.
- `traceConvergenceStatement` proves the statement in
  [TraceIntegral](TraceIntegral.md). It gives the absolute convergence of
  $A(s,\chi)$ for $\Re s<1/2$.
- `scalarFourierClosure` represents $\widehat\phi$ and $\widehat\varphi$ by
  Schwartz–Bruhat functions. Self-duality (`IsSelfDual`) gives
  $\widehat{\widehat\phi}(t)=\phi(-t)$, and similarly on $E$.
- `PadicAbelian.zeta_integrable` gives absolute convergence of
  $\int f(x)\xi(x)|x|^{t-1}dx$ for a Schwartz–Bruhat $f$. It applies when
  $\|\xi(\varpi)\|q^{-\Re t}<1$ for a uniformizer $\varpi$.
  `convergesAt_uniformizer` checks this condition for a unitary $\xi$ and
  $\Re t>0$, using $q>1$ (`residueCardinality_gt_one`). The four Tate
  integrals of the statement have $\Re t=2\Re s,\ 1-\Re s,\ \Re s,\
  1-2\Re s$. These are all positive.

## The kernel

Write $|\cdot|$ for `LocalField.residueNormalizedAbsoluteValue`. The
function `kern χ s` sends $z\neq0$ to $\chi(z)|z|^{s-1}$ and $0$ to $0$.
`zetaIntegrand_eq` identifies the integrand of `PadicAbelian.zeta` with
$f\cdot$`kern χ s`, by
`PadicField.TopologicalData.residueNormalizedAbsoluteValue_eq_normalizedAbs`.
`lineIntegrand_eq` identifies the integrand of $A(s,\chi)$ with
$y\mapsto$ `kern χ s (1 + y)`. The kernel is multiplicative (`kern_mul`).
Multiplying it by $|z|$ raises $s$ by one (`kern_mul_abs`). It is
measurable (`measurable_kern`).

Two scaling facts carry the proof.

- For an additive Haar measure $\mu$ on a local field and $w\neq0$,
  $\mu$ is carried to $|w|^{-1}\mu$ by $z\mapsto wz$ (`map_mul_left`).
  Hence (`integral_kern_scale`)
  $$\int H(wz)\chi(z)|z|^{s-1}d\mu(z)
    =\chi^{-1}(w)|w|^{-s}\int H(z)\chi(z)|z|^{s-1}d\mu(z),$$
  and the same holds for absolute values (`integral_norm_kern_scale`,
  `integrable_kern_scale_iff`). The factor $\chi^{-1}(w)|w|^{-s}$ is
  `kern χ⁻¹ (1 - s) w`.
- For $x\in F$ one has $|x|_E=|x|_F^2$ (`abs_algebraMap`, via the norm).
  Therefore `kern χ s x` $=$ `kern χ₀ (2s - 1) x` (`kern_algebraMap`). On
  $E_0$, the map $y\mapsto ay$ carries $dy$ to $|a|_F^{-1}dy$ for
  $a\in F^\times$ (`map_lineScale`, from the formula for $dy$ above).

## Step A: the trace decomposition (`stepA`)

Put $\Phi(z)=\phi(\tfrac12\operatorname{Tr}z)$. Then
$\Phi(x+y)=\phi(x)$ for $x\in F$, $y\in E_0$ (`trace_traceSum`). By the
formula for $dz$,
$$\int_E\Phi(z)\chi(z)|z|^{s-1}dz
  =|2|_E^{1/2}\int_{F\times E_0}\phi(x)\chi(x+y)|x+y|^{s-1}d(x,y).$$
For $x\neq0$ write $x+y=x(1+x^{-1}y)$ (`traceSum_eq_mul`). Substituting
$y\mapsto xy$ on $E_0$ gives
$$\int_{E_0}\phi(x)\chi(x+y)|x+y|^{s-1}dy=\phi(x)\chi_0(x)|x|_F^{2s-1}A(s,\chi).$$
The factor $\chi(x)|x|_E^{s-1}|x|_F$ is $\chi_0(x)|x|_F^{2s-1}$
(`stepA_factor`). The same computation for absolute values bounds the
iterated integral of $|\cdot|$ by the product of the absolutely convergent
$Z_F(2\Re s,|\chi_0|,|\phi|)$ and $A(\Re s,|\chi|)$. So the integrand is
integrable on $F\times E_0$ (`integrable_prod_iff`), and Fubini gives
$$\int_E\Phi(z)\chi(z)|z|^{s-1}dz=|2|_E^{1/2}Z_F(2s,\chi_0,\phi)A(s,\chi),$$
with $\Phi\chi|\cdot|^{s-1}$ integrable on $E$.

## Step B: the substitution $z\mapsto wz$ (`stepB`)

By the first scaling fact, for $w\neq0$,
$$\widehat\varphi(w)\int_E\Phi(wz)\chi(z)|z|^{s-1}dz
 =\widehat\varphi(w)\chi^{-1}(w)|w|^{-s}\int_E\Phi(z)\chi(z)|z|^{s-1}dz.$$
The analogous identity for absolute values and the absolute convergence of
$Z_E(1-s,\chi^{-1},\widehat\varphi)$ make
$(w,z)\mapsto\widehat\varphi(w)\Phi(wz)\chi(z)|z|^{s-1}$ integrable on
$E\times E$. Integrating in $w$ and exchanging the integrals gives
$$\Bigl(\int_E\Phi\,\chi|\cdot|^{s-1}dz\Bigr)Z_E(1-s,\chi^{-1},\widehat\varphi)
 =\int_E\Bigl(\int_E\Phi(wz)\widehat\varphi(w)dw\Bigr)\chi(z)|z|^{s-1}dz.$$

## Step C: Fourier inversion for fixed $z$ (`stepC`)

Fix $z\in E$. Fourier inversion on $F$ gives
$\phi(t)=\int_F\psi_F(-xt)\widehat\phi(x)dx$. Since the trace is $F$-linear,
$\psi_F(-\tfrac12x\operatorname{Tr}(wz))=\psi_E(-\tfrac12wxz)$ for $x\in F$.
The double integrand in $(w,x)$ is bounded by
$|\widehat\varphi(w)||\widehat\phi(x)|$. This bound is integrable because
both functions are continuous with compact support. Exchanging the
integrals and applying Fourier inversion on $E$ gives
$$\int_E\phi(\tfrac12\operatorname{Tr}(wz))\widehat\varphi(w)dw
 =\int_F\widehat\phi(x)\varphi(\tfrac12xz)dx.$$
This identity holds for every $z$, so the outer $z$-integral of Step B
can be rewritten pointwise.

## Step D: the second substitution (`stepD`)

For $x\neq0$ the first scaling fact with $w=x/2$ gives
$$\int_E\varphi(\tfrac12xz)\chi(z)|z|^{s-1}dz
 =\chi^{-1}(\tfrac x2)|\tfrac x2|_E^{-s}Z_E(s,\chi,\varphi).$$
By `kern_algebraMap` the factor equals
$\chi_0^{-1}(x)|x|_F^{-2s}\cdot\chi^{-1}(\tfrac12)|\tfrac12|_E^{-s}$
(`stepD_factor`). The analogous computation for absolute values and the
absolute convergence of $Z_E(s,\chi,\varphi)$ and
$Z_F(1-2s,\chi_0^{-1},\widehat\phi)$ justify the exchange of the $x$- and
$z$-integrals. Hence
$$\int_E\Bigl(\int_F\widehat\phi(x)\varphi(\tfrac12xz)dx\Bigr)\chi(z)|z|^{s-1}dz
 =\chi^{-1}(\tfrac12)|\tfrac12|_E^{-s}Z_E(s,\chi,\varphi)
   Z_F(1-2s,\chi_0^{-1},\widehat\phi).$$

## Assembly

`core` chains Steps A–D for arbitrary local fields. Here $dy$ is a multiple
of the image of $dx$ on the skew line, $dz$ is a multiple $c$ of the image
of $dx\times dy$, and the five integrability hypotheses hold. It proves
$$c\,Z_F(2s,\chi_0,\phi)A(s,\chi)Z_E(1-s,\chi^{-1},\widehat\varphi)
 =\chi^{-1}(\tfrac12)|\tfrac12|_E^{-s}Z_E(s,\chi,\varphi)
   Z_F(1-2s,\chi_0^{-1},\widehat\phi).$$
In `traceFourier` the constant is $c=|2|_E^{1/2}$, which is
`TateRecovery.absPower two (1/2)` (`absPower_half`). The constant
$\chi^{-1}(\tfrac12)|\tfrac12|_E^{-s}$ equals
$\chi(2)\cdot$`TateRecovery.absPower two s` (`kern_inv_two`). The
remaining hypotheses of `core` are the convergence facts listed under
Inputs. Rewriting each `PadicAbelian.zeta` and `lineIntegral` in kernel form
then turns `core` into the statement.
