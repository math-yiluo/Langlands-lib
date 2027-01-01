# Cross correlation of archimedean tensor kernels

Let $G$ be the infinite adelic general linear group over a number field, and
let $m$ be any left Haar measure on $G$. For smooth compactly supported $f,g$,
`kpArchCrossCorrelation` is the smooth compactly supported kernel

$$
  C_m(f,g)(x)=\int_G \overline{f(a)}\,g(ax)\,dm(a).
$$

The construction extends `ArchimedeanUnitary.correlation` in
`ArchimedeanCharacterKernels` to two arguments. It uses the same convolution
on the real matrix model, pairing the adjoint of the first kernel with the
second against the inverse of the transported measure. Substitution by
inversion and the coordinate map gives the displayed integral. Specializing
to $f=g$ recovers `correlation`.

## Factorization

The continuous local analogue `kpCompactCrossCorrelation` is defined directly
by integration. The integrand has uniform compact support in the integration
variable inside the closed support of the first factor. This gives continuity
in $x$. Its integral vanishes outside the compact image of the two closed
supports under $(a,b)\mapsto a^{-1}b$.

Suppose $f$ and $g$ are `KPArchPureKernel`, with local factors $b_v,c_v$.
For the transported product $p$ of the local measures $\mu_v$, the integrand
is a product since the completion coordinates respect multiplication.
`kpArchTensorIntegral` in `KPArchTensorSpace` therefore gives

$$
  C_p(f,g)(x)=\prod_{v\mid\infty} C_{\mu_v}(b_v,c_v)(x_v).
$$

Haar uniqueness yields $m=\lambda p$. There is at least one infinite place,
so multiplying the factor at that place by $\lambda$ absorbs the scalar.
This proves `KPArchPureKernel.cross` for arbitrary Haar normalization.

## Finite sums

The same absorption argument lets `kpArchTensorSpace.add_induction` reduce
an additive assertion on the span to the pure kernels and zero. Each cross
integrand is continuous and supported in the closed support of the first
kernel, hence integrable. Additivity of the integral in each argument and
two applications of this induction give `kpArchTensorSpace.cross_mem`.
Its diagonal case `kpArchTensorSpace.correlation_mem` shows that the positive
tests used in `KPNormalizedArchTrace.tensor_approximate` remain in the span.
