# Fourier transforms of test functions pulled back along the norm

The module `Langlands.Endoscopy.SU21.NormFourier` (namespace
`Langlands.Endoscopy.SU21.NormInduction`) computes the Fourier transform on
$E$ of $\hat f\circ N$ for the indicator $f$ of a small ball in $F$. This is
the key input of the proof of `Langlands.Endoscopy.SU21.GammaInductionStatement`
(see `GammaInductionProof.md`). The notation follows `NormPushforward.md` and
`NormGauss.md`. For a Haar measure $\mu$ and a unitary character $\psi$,
`fourierIntegral ψ μ f y` is $\hat f(y)=\int\psi(xy)f(x)\,d\mu(x)$.

## Small balls

`normBall T t δ` is the closed ball $\{x:|x-t|\le\delta\}$. For $\delta>0$ it is
clopen and compact (`isClopen_normBall`, `isCompact_normBall`), so its
indicator is a Schwartz–Bruhat function (`normBall_indicator_mem`). Fix
$k\ge1$ and $t\neq0$, and write $B_k(t)$ for the ball about $t$ of radius
$|t|q^{-k}$.

- `mem_normBall_unit`: every $x\in B_k(t)$ is nonzero with $|x|=|t|$, and
  $\tilde\chi(x)=\tilde\chi(t)$ for every quasicharacter $\chi$ of conductor
  at most $k$. Indeed $x/t\in1+\mathfrak p^k$.
- `zeta_normBall`: for such $\chi$,
  $Z(\mathbf 1_{B_k(t)},\chi,s)=\mu(B_k(t))\,\tilde\chi(t)\,|t|^{s-1}$, since
  the zeta integrand is constant on the ball.
- `normalizedAbs_inv`, `neg_mem_normBall_iff`, `inv_mem_normBall_iff`:
  $|x^{-1}|=|x|^{-1}$, $-y\in B(t,\delta)\iff y\in B(-t,\delta)$, and
  $y^{-1}\in B_k(t)\iff y\in B_k(t^{-1})$.
- `exists_bound_of_hasCompactSupport`: a compactly supported function on $F$
  vanishes outside some ball about $0$.

## Inversion

`integral_comp_inv`: for every $H$,
$$\int H(x^{-1})\,dx=\int|y|^{-2}H(y)\,dy.$$
*Proof.* The measure $|x|^{-1}dx$ on $F^\times$ is a Haar measure of the
multiplicative group (`TateRecovery.multiplicativeHaar`). It is regular, hence
invariant under inversion because the group is commutative. Two applications
of `TateRecovery.tateIntegral_to_additive` compare additive and multiplicative
integrals. The first, at exponent $1$, is applied to $H(x^{-1})$. The second,
at exponent $-1$, is applied to $H$. The left side becomes
$\int_{F^\times}H(x^{-1})|x|\,d^\times x$ and the right side becomes
$\int_{F^\times}H(y)|y|^{-1}\,d^\times y$; the set $\{0\}$ is null.
Inversion invariance identifies the two.

## Pullback along the norm

`comp_norm_mem`: if $\varphi$ is Schwartz–Bruhat on $F$, then $\varphi\circ N$
is Schwartz–Bruhat on $E$. It is locally constant because $N$ is continuous
(`continuous_algebraNorm`). The function $\varphi$ vanishes for $|y|>R$
(`exists_bound_of_hasCompactSupport`). Since $|z|_E=|N(z)|$
(`normalizedAbs_relative_norm`), $\varphi\circ N$ vanishes outside the compact
ball $|z|_E\le R$ of $E$.

`fourier_comp_norm`: let $\psi$ be self-dual for $dx$, let $dz$ be a Haar
measure on $E$, and let $\psi_E=\psi\circ\operatorname{Tr}$. There is a
constant $c$ with the following property. For $k\ge1$ at least the conductor
of $\eta$, every $t\neq0$ and every $w\in E$,
$$\widehat{(\hat f\circ N)}^{\,\psi_E}(w)
 =c\,\tilde\eta(t)\,|t|\;\hat h(N(w)),$$
where $f=\mathbf 1_{B_k(t)}$ and $h=\mathbf 1_{B_k(-t^{-1})}$. The ball
$B_k(-t^{-1})$ has radius $|t^{-1}|q^{-k}$. The constant $c$ is the one of
`gauss_E`.

*Proof.* $\hat f$ is Schwartz–Bruhat (`scalarFourierClosure`), so it vanishes
for $|y|>R$. Choose $\rho$ with $\rho>R$, $\rho|t|\ge R_0$ and
$|w|_E\le\rho|t|^2$, where $R_0$ comes from `gauss_E`. Then $\hat f(N(z))=0$
for $|z|_E>\rho$, and
$$\widehat{(\hat f\circ N)}(w)
 =\int_{|z|_E\le\rho}\int_F\psi\big(\operatorname{Tr}(zw)+xN(z)\big)f(x)\,dx\,dz.$$
The two-variable integrand is continuous with compact support, so the order of
integration may be exchanged (`integral_integral_swap_of_hasCompactSupport`).
For $x\in B_k(t)$ we have $|x|=|t|$, so `gauss_E` applies to the inner
integral. It gives $c\,\tilde\eta(t)|t|^{-1}\psi(-N(w)x^{-1})$, since
$\tilde\eta(x)=\tilde\eta(t)$ on the ball. It remains to compute
$\int_{B_k(t)}\psi(-N(w)x^{-1})\,dx$. By `integral_comp_inv` this is
$\int|y|^{-2}\mathbf 1_{B_k(t)}(y^{-1})\psi(-N(w)y)\,dy
 =|t|^2\int_{B_k(t^{-1})}\psi(-N(w)y)\,dy$.
The substitution $y\mapsto-y$ (`integral_comp_mul_left` with $a=-1$) turns this
into $|t|^2\,\hat h(N(w))$.
