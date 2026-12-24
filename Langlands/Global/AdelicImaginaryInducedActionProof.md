# The imaginary family on the completed inducing space

`Langlands.Global.imaginaryInducedAction` proves
`ImaginaryInducedActionStatement`. See [the statement](AdelicImaginaryInducedAction.md)
for the section convention and the relation with Arthur §7 and
Mœglin–Waldspurger VI.2.1. The proof below derives the action on this particular
completion from the [zero-parameter realization](../TraceFormula/TwistedDiscrete/ProperLevi/InducedRealizationProof.md)
and the [finite span of normalized convolutions](AdelicNormalizedConvolutionImaginarySpanProof.md).

Fix an inducing parabolic `X` and put $H=G(\mathbb A_F)$. Write $V$ for
the ambient $L^2$ space on $K\times (M(F)\backslash M(\mathbb A_F))$ with
measure `X.measure`, and $W$ for `X.Space`. Thus $W$ is the closed span
in $V$ of the restrictions $rv(k,[m])=v(mk)$ of the square-integrable
inducing forms. The section $v$ already includes the half modulus.

## Multiplication by the height ratio

Write $p_\nu(g)=\exp\langle i\nu,H_P(g)\rangle$ and
$q_\nu(y,g)=p_\nu(gy)/p_\nu(g)$. The quotient has modulus one.
Left multiplication of $g$ by any element of $P(\mathbb A)$ leaves it
unchanged. In particular, evaluating at $g=mk$ in the restriction model gives
$q_\nu(y,k)$, independent of the Levi coordinate and its chosen lift.
Expanding the parameter in the coordinate basis of the real chart `X.e`
expresses the exponent as a finite sum of products of coordinates and
continuous functions of $g$. This gives joint continuity of the ratio
in the chart coordinates, $y$ and $g$.

`exists_continuous_pointwiseL2` lifts pointwise complex linear isometries
$U(z,b(a))$ to $L^2$ over an arbitrary measure. It assumes a first-countable
parameter space for $z$, almost everywhere strong measurability of $b$,
and continuity of $(z,t)\mapsto U(z,t)v$ for every $v$.
For a fixed vector $f$ the scalar product
between two transformed vectors is continuous by dominated convergence,
with bound $\|f(a)\|^2$. The norm identity for the difference gives strong
continuity, and the isometry bound gives joint continuity in the input vector.
This proof needs no separability hypothesis on the fibre Hilbert space.

Apply this lemma with $z=(x,y)$, $\nu=X.e(x)$ and $b(k,[m])=k$, using
multiplication by $q_\nu(y,k)$. After zero-parameter right translation
$R_y$ and inclusion $J:W\hookrightarrow V$, this gives the isometry
$$
  U_\nu(y)h = q_\nu(y,\cdot)\,J(R_y h) \in V .
$$
The full continuous section graph of `inducedRealization`, with trivial
character, gives the section $g\mapsto v(gy)$ for $R_yh$ whenever $v$ is
a section of $h$. Thus $U_\nu(y)h$ is represented almost everywhere by
the restriction of $g\mapsto q_\nu(y,g)v(gy)$. Both covariance conditions
still hold by left parabolic invariance of the ratio.

## Invariance of the completion

For an inducing form $v$ representing $h$ and a continuous compactly
supported kernel $\varphi$, take the Bochner integral
$\int_H\varphi(y) U_\nu(y)h\,dy$. The integrand is continuous with compact
support, hence integrable for adelic Haar measure.
The restriction as a function of the integration variable, compact element
and rational Levi class is continuous. This follows by descent of a continuous
function invariant under the rational Levi subgroup. Thus
[`coeFn_integral_l2_ae_eq`](../Analysis/L2BochnerRepresentative.md)
identifies the integral almost everywhere with the
restriction of `inducedConvolution`. Equality of the two formulas for the
normalized translate follows by applying the injective parameter twist.

For a left-finite test, `finite_convolution` obtains a finite expansion
from `normalizedConvolutionFiniteSpan_of_imaginarySpan` and
`normalizedConvolutionImaginarySpan`. Specializing its coefficients at
$i\nu$ and applying `represents_sum` puts the integral in $W$. For each
$w\in W^\perp$, conjugate linearity in the first variable gives
$$
  \int_H \overline{\varphi(y)}\langle U_\nu(y)h,w\rangle\,dy
  = \left\langle\int_H\varphi(y)U_\nu(y)h\,dy,w\right\rangle = 0 .
$$
`eq_zero_of_forall_leftFiniteTestFunction` shows that the continuous
coefficient vanishes at every $y$. Hence $U_\nu(y)h\in W^{\perp\perp}=W$.
For fixed $\nu,y$ the preimage of $W$ under $U_\nu(y)$ is a closed subspace
containing the generators, so it contains all of $W$. Only the averages
need a finite expansion.

## Representation and normalization

Restriction to the closed space preserves joint strong continuity. On forms,
composition can be computed using the continuous section property of the
first translate. The unit and product laws follow from `parameterRightAction`
and extend by `ext_on_forms`, which tests continuous linear maps on the
generating restrictions. The resulting isometries are unitary since
the operator for $y^{-1}$ inverts the operator for $y$.
The integral formula passes to the restricted action
by commuting the continuous inclusion with the Bochner integral. At zero the
height ratio equals one, so the section formula is ordinary right translation.
Any two such actions agree on the generating forms and hence everywhere.
