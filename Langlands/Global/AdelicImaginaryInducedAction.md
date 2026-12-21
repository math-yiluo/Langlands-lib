# The imaginary right actions on completed discrete induction

`ImaginaryInducedActionStatement` states existence and comparison at zero.
It uses the common group data `InductionData` and a single
[`InducingParabolic`](../TraceFormula/TwistedDiscrete/ProperLevi/InducingParabolic.md)
`X`. Thus the field is a number field, the group is connected reductive,
and the parabolic has a root presentation, a Levi projection and a geometric
unipotent radical. The data include a maximal compact giving Iwasawa
decomposition, a compatible Levi Haar measure, a full real character chart
`X.e`, a continuous nonnegative compactly supported cutoff of integral one,
a closed matrix realization and the smoothness and differential data of
the inducing forms.

`X.Space` is exactly `inducedHilbertSpace`, the closed span of the classes
of restrictions of square-integrable inducing forms. This includes residual
inducing data. For such a form $v$ representing $h$ by Iwasawa restriction,
`IsImaginaryInducedAction X ρ` requires that $\rho(\nu)(y)h$ be represented by

$$
g\longmapsto v(gy)\frac{\exp\langle i\nu,H_P(gy)\rangle}
                            {\exp\langle i\nu,H_P(g)\rangle}.
$$

This is `parameterRightAction` at `imaginaryParameter F X.P ν`. The
representation is complex linear and norm preserving, hence unitary by the
group inverse. For each vector the orbit is jointly continuous in the
coordinates of $\nu$ and in $y$. The formula for `average` uses the same
restriction equivalence almost everywhere for `X.measure`. It identifies the
strong integral against any continuous compactly supported scalar kernel
with `inducedConvolution`. Its `inducedRightTranslate` uses the reciprocal
height power, equivalently the displayed quotient by
`heightPower_neg_mul`. This formulation does not require translates of
individual forms to remain compact finite. At $\nu=0$ the multiplier is
one. The statement also requires equality with every `X.IsRightAction` on
the same space, as representations on the whole completion.

## Source and derivation

J. Arthur, *An introduction to the trace formula*, §7, pp. 32–35 (volume
PDF pp. 44–47, `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`,
SHA-256 `88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`),
uses standard parabolics over $\mathbb Q$ and compatible measures. His
formula on p. 33 has $\lambda+\rho_P$ in the exponent. In the Library
$v(g)=\phi(g)\exp\langle\rho_P,H_P(g)\rangle$, which absorbs both
half-modulus factors. His Hilbert space is independent of $\lambda$.
Mœglin and Waldspurger, *Spectral Decomposition and Eisenstein Series*,
VI.2.1, pp. 259–260, in `moeglin-waldspurger-1995-spectral-decomposition`,
file `9.4.2_pp_259_272_Spectral_decomposition.pdf`
(`moeglin-waldspurger-1995-spectral-decomposition-vi2`, SHA-256
`aeed96df43d7724c109e2bd8a977c3f85798c5a10ba5903d860c4e0703206c1c`),
use discrete Levi data with a central character and in (iv) assume a
number field for the measurable family description. Here the split
component is removed in the inducing model, with no fixed character on
the remaining centre. The parameter ranges over the full imaginary axis,
so restriction to relative parameters is available.

The statement specializes normalized induction to the Library's presented
parabolics. Joint continuity, the Bochner representative and equality at
zero are explicit analytic consequences to establish in this model. The
unit-modulus height ratio depends only on the compact coordinate of the
restriction. This allows one to use the zero-parameter translation norm
and continuity, then convolution against left-finite tests to check membership
in the closed inducing space. Agreement at zero can be checked on the
spanning restrictions. This module states these results without proofs.
