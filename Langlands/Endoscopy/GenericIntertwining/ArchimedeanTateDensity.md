# Fourier densities for the archimedean split root

This calculation supplies the Tate kernels for the archimedean reduction of
AGIKMS v3, §2.6, pp. 52–53. The convolution is motivated by the split
rank-one integral in §2.7, Proposition 2.7.3. The argument here uses the
archimedean Tate functional equations and an integrable translated difference.

`RealRoot.pairing` uses the positive exponential with Lebesgue measure.
`ComplexRoot.pairing` uses the positive exponential of the trace with twice
Lebesgue measure. For $x\ne 0$ the real kernel is
$\operatorname{sgn}(x)^e |x|^{u-1}$ for $e\in\{0,1\}$ and the complex kernel
is $(x/\|x\|)^m\|x\|^{2u-2}$ for $m\in\mathbb Z$. Both vanish at zero.
Each `power` lemma proves multiplicativity off zero, the norm formula and
real differentiability at one. In particular the complex angular part allows
negative weights.

In $0<\Re u<1$, each `density` lemma computes the transform on compactly
supported smooth tests. The density is the dual kernel at $1-u$ (parity $e$
or angular weight $-m$) times

$$
 i^e\frac{\Gamma_{\mathbb R}(u+e)}{\Gamma_{\mathbb R}(1-u+e)}
 \quad\text{or}\quad
 i^{|m|}\frac{\Gamma_{\mathbb C}(u+|m|/2)}{\Gamma_{\mathbb C}(1-u+|m|/2)}.
$$

The proof views the test as a Schwartz function and applies the Tate equation
with dual character and parameter. The denominator has argument with positive
real part. Over the reals the positive sign selects the inverse Fourier
transform in Mathlib.

Let $f$ be continuous and integrable and $g=K*f$ pointwise. For $y\ne0$ and
$\psi(t y)\ne1$, `coefficient` proves integrability of $g-g(\cdot-t)$
and evaluates its transform at $y$ divided by $1-\psi(t y)$ as the density
at $y$ times the transform of $f$ at $y$. This follows from
`PowerKernel.coefficient` for $0<\Re u<1$ over the reals and
$0<\Re u<1/2$ over the complex numbers. The upper bounds come from
integrability of the difference at infinity. The calculation assumes the
convolution formula and makes no identification of the regularized value
with a continued Jacquet integral.
