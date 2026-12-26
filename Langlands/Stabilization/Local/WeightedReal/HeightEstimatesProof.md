# Proof of the elliptic estimates for a fixed inducing Levi

`heightEstimates` proves `HeightEstimatesStatement` of
`Langlands.Stabilization.Local.WeightedReal.HeightEstimates` (see
[HeightEstimates](HeightEstimates.md)). This is the analytic passage in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
V.1.2, printed pp. 470–471, from a finite descent formula with Schwartz
spectral summands to the estimates (1) and (2) for a fixed inducing Levi. The
proof combines three results of the Library:

- `heightType` ([HeightTypeProof](HeightTypeProof.md)) proves
  `HeightTypeStatement`: uniform exponential type for smooth functions with
  support in a fixed compact set, and a fixed compact support for products
  with a projected cutoff under joint injectivity;
- `projectedFourier` ([HeightFourierProof](HeightFourierProof.md)) proves
  `ProjectedFourierStatement`: Fourier inversion for a cutoff on a projected
  height;
- `heightDecay` ([HeightDecayProof](HeightDecayProof.md)) proves
  `HeightDecayStatement`: the uniform rapid bound after a projected cutoff for
  a finite sum of spectral families.

## Notation

Write $V=\mathbb R^n$ with its Euclidean norm, and identify the elliptic
parameters `Parameter n` with $\mathbb C^n$ with the Euclidean norm
$\|w\|_2$. The transforms `heightLaplace` take arguments in `Fin n → ℂ`, with
the maximum norm $\|z\|_\infty$; the passage between the two is
`WithLp.ofLp`. Let $a$ be the operator norm of the identity map from
$(\mathbb C^n,\|\cdot\|_\infty)$ to $(\mathbb C^n,\|\cdot\|_2)$ (the private
`coordNorm`), so that $\|w\|_2\le a\|w\|_\infty$. For $\tau$, $k\in s$ and a
test vector $f\in T$, let
$$
H_{k,\tau,f}=\texttt{heightCoefficient}(J_{k,\tau}(f)),\qquad
g_{k,\tau,f}(x)=H_{k,\tau,f}(x)\,b(px),
$$
and let $L_{\tau,f}=\sum_{k\in s}d_kJ_{k,\tau}(f)$ be the full spectral
function. Since `heightCoefficient` uses the character $e(-\langle t,X\rangle)$,
$H_{k,\tau,f}$ is Mathlib's Fourier transform of the Schwartz function
$J_{k,\tau}(f)$. It is therefore smooth (the private lemma
`coefficient_smooth`) and integrable. Through
`SchwartzMap.fourierTransformCLM` it is additive and homogeneous in the
Schwartz function (`coefficient_add`, `coefficient_smul`), hence, since
$J_{k,\tau}$ is complex linear, in $f$.

## One radius for all summands

The private lemma `profile_control` applies the second part of `heightType`
to $p$, $q_k$, the cutoff $b$ and the compact set $S_k$, for each $k\in s$.
It gives a compact $K_k\subset V$ such that for every smooth $F$ on $V$ with
$q_k(\operatorname{tsupp}F)\subset S_k$, the product $F\cdot(b\circ p)$ is
smooth with topological support in $K_k$. By hypothesis this applies to
$F=H_{k,\tau,f}$ for all $\tau$ and $f$. The finite union
$K=\bigcup_{k\in s}K_k$ is compact, and the first part of `heightType`
applied to $K$ gives one $r>0$ such that every smooth function supported in
$K$ has height type $r$ (`HasHeightType`). Hence every $g_{k,\tau,f}$ is
continuous, has compact support and has height type $r$, with $r$
independent of $k$, $\tau$ and $f$. The radii of the individual $K_k$ are not
used.

## The linear family

The private lemma `transform_linear` defines
$$
F(f)_\tau(w)=\sum_{k\in s}d_k\,\texttt{heightLaplace}(g_{k,\tau,f})(w)
=\sum_{k\in s}d_k\int_V e^{\sum_j w_jx_j}g_{k,\tau,f}(x)\,dx
$$
(`laplace_integral` rewrites `heightLaplace` in this form). By the
additivity and homogeneity of $H_{k,\tau,f}$ in $f$, and of $J_{k,\tau}$,
one has $g_{k,\tau,f+f'}=g_{k,\tau,f}+g_{k,\tau,f'}$ and
$g_{k,\tau,cf}=c\,g_{k,\tau,f}$. Each integrand is continuous with compact
support, hence integrable, so the integrals are additive and the constant
$c$ comes out. Thus $F:T\to$ `(fixedHeightData n m).Family` is complex
linear, and the second conjunct of the conclusion, the formula for $F$, holds
by definition.

## The elliptic estimates

*Entire.* Each $\texttt{heightLaplace}(g_{k,\tau,f})$ is differentiable on
$\mathbb C^n$ by the first clause of `HasHeightType`. Composing with the
continuous linear coordinate equivalence `Parameter n ≃ (Fin n → ℂ)` and
taking a finite sum of constant multiples shows that $F(f)_\tau$ is entire.

*Slice bounds (1).* Fix $N$. The rapid clause of `HasHeightType` gives
$D>0$ with
$$
|\texttt{heightLaplace}(g)(z)|\,(1+\|z\|_\infty)^N\le D\,e^{r\|\operatorname{Re}z\|_\infty}.
$$
The private lemma `type_slice` converts this into `SliceBound r N` in the
Paley–Wiener coordinates with the constant $D(1+a)^N$, using
$$
1+\|w\|_2\le(1+a)(1+\|w\|_\infty),\qquad
\|\operatorname{Re} w\|_\infty\le\|\operatorname{Re} w\|_2 ,
$$
the second because each coordinate of `realPart w` is bounded by its
Euclidean norm. The weight of `SliceBound` is
$(1+\|w\|_2)^Ne^{-r\|\operatorname{Re}w\|_2}$, so the exponential factors
cancel. The private lemma `slice_sum` passes to the finite sum
$\sum_kd_k(\cdot)$ by the triangle inequality, with constant
$\sum_{k\in s}|d_k|D_k$ and the same radius $r$. The hypothesis $N>0$ of
`EllipticEstimates` is not needed.

*Uniform bound on the imaginary axis (2).* Fix $N$ and take the continuous
seminorms $\alpha_k$ of the hypothesis at degree $N$. Since
$m(\tau)\ge0$, its norm as a real number is $m(\tau)$, so `heightDecay`
applies with $\mu(\tau)=m(\tau)$ and $J_k(\tau,f,\cdot)=J_{k,\tau}(f)$, which
are continuous as Schwartz functions. It gives a continuous seminorm $\beta$
on $T$ with
$$
\bigl|\texttt{spectralCutoff}\,i\,L_{\tau,f}\,b\,(u)\bigr|\,
(1+m(\tau)+\|u\|)^N\le\beta(f)
$$
for all $\tau$, $f$ and $u\in V$, together with the identity
$$
\texttt{spectralCutoff}\,i\,L_{\tau,f}\,b\,(u)
=\sum_{k\in s}d_k\,\texttt{spectralCutoff}\,i\,J_{k,\tau}(f)\,b\,(u).
$$
The transfer of this bound to the Paley–Wiener coordinates uses the
imaginary-axis identity of the next section and is made in the private
lemma `lift_axis`. Write $\iota(u)$ for the parameter with coordinates
$2\pi\mathrm i u_j$, that is `WithLp.toLp 2 (shiftedHeightParameter 0 u)`
(the private `axisPoint`). Every $w$ with `realPart w = 0` equals
$\iota(u)$ for $u_j=\operatorname{Im}(w_j)/(2\pi)$ (`axis_surj`). Each
coordinate of $\iota(u)$ has absolute value $2\pi|u_j|\le2\pi\|u\|_2$, so
$\|\iota(u)\|_2\le2\pi a\|u\|_2$ (`axis_bound`) and
$$
1+m(\tau)+\|\iota(u)\|_2\le(1+2\pi a)\,(1+m(\tau)+\|u\|_2).
$$
Hence the seminorm $(1+2\pi a)^N\beta$, which is continuous, bounds
$(1+m(\tau)+\|w\|)^N|F(f)_\tau(w)|$ on the imaginary axis.

## The imaginary-axis identity with the projected cutoff

The third conjunct asserts
$F(f)_\tau(\iota(u))=\texttt{spectralCutoff}\,i\,L_{\tau,f}\,b\,(u)$.
By the formula for $F$ and the second clause of `HasHeightType`,
$$
F(f)_\tau(\iota(u))=\sum_{k\in s}d_k\,\texttt{heightLaplace}(g_{k,\tau,f})(\iota(u))
=\sum_{k\in s}d_k\,\texttt{heightHat}(g_{k,\tau,f})(u).
$$
For each summand the private lemma `cutoff_of_schwartz` applies
`projectedFourier` to the Schwartz function $J=J_{k,\tau}(f)$ and the
cutoff $b$, with the adjunction $\langle it,X\rangle=\langle t,pX\rangle$.
Its hypotheses hold: $J$ is continuous and integrable; $b$ is a compactly
supported smooth function, hence a Schwartz function
(`HasCompactSupport.toSchwartzMap`), so it is continuous and integrable;
$t\mapsto\widehat b(-t)$ is its Fourier transform by `heightHat_neg`, hence
a Schwartz function and integrable; and $H_{k,\tau,f}$, the Fourier
transform of $J$, is integrable. The last clause of `projectedFourier` gives
$$
\texttt{spectralCutoff}\,i\,J\,b\,(u)=\texttt{heightHat}\bigl(x\mapsto H_{k,\tau,f}(x)\,b(px)\bigr)(u).
$$
Summing with the coefficients $d_k$ and using the identity for the cutoff
of the sum from `heightDecay` (at degree $0$, with the seminorms of the
hypothesis at $N=0$) gives the third conjunct. The same identity is used
above at every point of the imaginary axis to bound $F$ by $\beta$.

None of these arguments uses $n>0$, so they include rank zero.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
  tordue*, vol. 1, `moeglin-waldspurger-2016-twisted-stabilization-1`,
  V.1.2, printed pp. 470–471: the estimates (1) and (2) for
  $\varphi_{f,b,\tau}$, the descent formula, the expression of
  $\phi_{f',b,\tau}$ as the Laplace transform of a smooth function with
  support in a compact set depending only on $b$ and the support of the test,
  which gives (1), and the bound on the weighted characters with the Schwartz
  bound for $\widehat b$, which gives (2). The Lean proof obtains the common
  compact support from `heightType` and the bound (2) from `heightDecay`.
- J.-L. Waldspurger, *La formule des traces locale tordue*,
  `waldspurger-2012-formule-traces-locale-tordue`, arXiv:1205.1100v2, §6.4,
  (6) and the proof of (8): the Fourier coefficient
  $X\mapsto J^{\tilde G}_{\tilde M}(\tilde\pi,X,f)$ is a Schwartz function
  whose support projects into the projection of the support of $f$. This is
  the support hypothesis on `heightCoefficient` in the statement.
