# Fourier moments for a simple complex root

In `Langlands.Endoscopy.Real.MixedRankTwo`, the analytic input is
`FourierEvaluationStatement`. The quotient calculation `phase_of_limits` is a
proved implication from that input. All measures and characters in the input
are fixed by the module `Langlands.LocalFactor.ArchimedeanScaling`. In particular,
`complexStandardCharacter` is the trace pullback of the positive real character,
so $\psi(-z)=\exp(-4\pi i\operatorname{Re}z)$, and
`complexStandardMeasure.measure` is $2\,dx\,dy$ for $z=x+iy$.

## The transform to be proved

Let $d>0$ be the integral angular gap, $0\le j\le d$ an integer,
$\lambda=2\pi$ and $u=d/2+s$. For $\operatorname{Re}s>0$ the assertion
requires absolute integrability and the equality

$$
 F_j(s)=\int_{\mathbb C}\bar z^j(1+|z|^2)^{-1-u}\psi(-z)\,2\,dx\,dy
 =(-i)^j\frac{\lambda\,\lambda^u}{\Gamma(1+u)}L(u-j),
 \qquad
 L(v)=\int_{\mathbb R}\exp(vx-\lambda(e^x+e^{-x}))\,dx.
$$

`moment` is the integrand of `fourier` on the left. `transformed` is the
right side. The assertion also requires the integrability of `kernel v` for
all complex $v$ and analyticity of `transformed d j` on all of $\mathbb C$.
This gives the specified continuation through $s=0$. The Lean integral in
`fourier` is used only in the half-plane of convergence. In particular $j=d$
at $s=0$ would have a logarithmically divergent absolute integral.

### Origin of the analytic formula

This is an internal Fourier calculation for the Whittaker functional, motivated
by normalized induction and the normalization on the standard module in
AGIKMS v3, §§1.3–1.4, printed p. 18 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The transform is an independent analytic target. Here is its derivation.

Insert the Gamma integral for $(1+|z|^2)^{-1-u}$. Absolute convergence for
interchange follows by integrating in the Gamma variable $t$ first with real
part of the exponent, since the radial majorant at infinity is of order
$r^{j-d-1-2\operatorname{Re}s}\,dr$. At $t>0$ the Gaussian Fourier integral
with the generating factor $e^{w\bar z}$ is

$$
 \frac{2\pi}{t}\exp\left(\frac{(w-2i\lambda)^2+(-iw)^2}{4t}\right)
 =\frac{2\pi}{t}e^{-\lambda^2/t}e^{-i\lambda w/t}.
$$

The derivative of order $j$ at zero supplies $(-i\lambda/t)^j$. Derivatives
on compact $w$-sets are dominated by a polynomial times a Gaussian with a
linear exponential factor. In the remaining integral, put $t=\lambda e^x$.
The factors $t^u(\lambda/t)^j\,dt/t$ give $\lambda^u e^{(u-j)x}\,dx$.
The double exponential decay of the resulting kernel dominates all its
parameter derivatives locally uniformly, and the reciprocal Gamma factor
extends through its zeros. This gives the proposed entire formula.

## Checked sign and nonvanishing

`laplace_neg` proves $L(-v)=L(v)$ by reflection of Lebesgue measure.
`laplace_pos` passes to the real integral for real $v$ under integrability,
then uses continuity, nonnegativity and strict positivity at zero.
`prefactor_ne_zero` uses the positive real part of the Gamma argument.
Together these give `transformed_zero_ne_zero` for $j=0$ at $s=0$.
`transformed_reflection` proves the ratio of the two explicit transforms
because $d/2-d=-d/2$. `fourier_limit` uses continuity of the analytic
continuation and the identity in the open right half-plane along $s\downarrow0$.

For the signed antidiagonal with upper right entry $+1$, the two compact
numerators are $(-\bar z)^d$ and $(-1)^d$. Thus the values on the highest
vector and its right translate by $J$ are the limits of $a(-1)^d F_d(s)$ and
$a(-1)^d F_0(s)$ with a common $a\ne0$. `phase_of_limits` identifies those
limits by uniqueness, proves the second one nonzero and obtains
$A=(-i)^d B$. This is the order required by $Tf=c\,R(J)f$ and $\ell T=\ell$.
The Fourier statement concerns only scalar integrals. Applying the result to
an induced representation also requires the indicated Jacquet limits for its
Whittaker functional.
