# The trace-zero integral on the full half-plane

`Langlands.Endoscopy.SU21.traceIdentity` proves
[`TraceIdentityStatement`](TraceIdentity.md) for a quadratic tower $E/F$
of finite extensions of $\mathbf Q_p$, with the two field universes
independent. Write $E_0=\ker\operatorname{Tr}_{E/F}$, let $\chi$ be unitary
on $E^\times$, and put $\chi_0=\chi|_{F^\times}$. Use the self-dual measures
$dx,dy,dz$ on $F,E_0,E$ for $\psi_F$, the pairing
$(y,y')\mapsto\psi_F(yy')$, and $\psi_E=\psi_F\circ\operatorname{Tr}_{E/F}$,
respectively. With the corresponding ordinary Tate factors $\gamma_F$ for
$\chi_0$ and $\gamma_E$ for $\chi$, the formula is

$$
 A(s)=\int_{E_0}\chi(1+y)|1+y|_E^{s-1}\,dy
 =\chi(2)|2|_E^{s-1/2}\frac{\gamma_F(2s)}{\gamma_E(s)},
 \qquad \Re s<1/2.
$$

The integral converges absolutely and is analytic throughout this half-plane.
The quotient formula holds at every point where $\gamma_E(s)\ne 0$ and on
a punctured neighborhood of every point, including a common zero.

## Cancellation on the strip

For $0<\Re s<1/2$ the parameters $2s$ over $F$ and $s$ over $E$ both
lie in the unitary Tate strip. Restricting $\chi$ preserves unitarity.
For each field $K$, character $\xi$ and corresponding parameter $t$,
[`tateStrip`](../TateStripProof.md) gives nonvanishing of $\gamma_K(t)$,
regularity of the Euler factors and the equation

$$
 Z_K(1-t,\xi^{-1},\widehat f)=\gamma_K(t)Z_K(t,\xi,f).
$$

The Fourier kernel has positive sign and the zeta integral uses the
additive density $|x|_K^{t-1}$. To justify cancellation, `tateStrip_test`
chooses the [Euler test](../../LocalFactor/Abelian/ZetaEulerTest.md).
For an unramified character this is the indicator of $\mathcal O_K$.
For a ramified character it is $\xi^{-1}$ on $\mathcal O_K^\times$,
extended by zero. The zeta integral equals
$\mu(\mathcal O_K^\times)L(t,\xi)$ for the given additive Haar measure
$\mu$. The mass is positive by `haar_integer_units_masses`, and the
regular Euler value is nonzero by `lFactorAt_ne_zero_of_regular`.

Write $X,Y$ for these two nonzero integrals over $F,E$ respectively.
Substituting both functional equations into
[`traceFourier`](TraceFourierProof.md) gives

$$
 |2|_E^{1/2} X A(s)\bigl(\gamma_E(s)Y\bigr)
 =\chi(2)|2|_E^s Y\bigl(\gamma_F(2s)X\bigr).
$$

The factor on the left comes from the [self-dual trace decomposition](TraceMeasureProof.md).
The exponential definition of `absPower` gives
$|2|_E^{1/2}|2|_E^{s-1/2}=|2|_E^s$. Thus `cancel_tests` cancels the
nonzero product $|2|_E^{1/2}XY$, retaining the full normalization also at
$p=2$. It yields

$$
 A(s)\gamma_E(s)=\chi(2)|2|_E^{s-1/2}\gamma_F(2s).
$$

## Continuation and zeros

[`traceConvergenceStatement`](TraceConvergenceProof.md) supplies absolute
convergence and analyticity of $A$ on $D=\{s:\Re s<1/2\}$.
`TateRecovery.analyticAt_tateGamma` establishes analyticity of the
ordinary Tate expression for a unitary character at every $t$ with
$\Re t<1$. Indeed, `epsilonAt_differentiable` gives an entire epsilon
factor. The reflected factor $L(1-t,\xi^{-1})$ is regular and analytic
since $\Re(1-t)>0$. Finally, the reciprocal of `lFactor` is identically
one in the ramified case. In the unramified case it is the entire function
$1-\xi(\varpi)\exp(-t\log q)$ for a uniformizer $\varpi$ and residue
cardinality $q$. The double inverse simplifies even at a zero of this
function under Lean's field convention. This proves analyticity of the
product defining gamma without any regularity hypothesis on $L(t,\xi)$.

Consequently both sides of the product identity are analytic on $D$.
They agree near $1/4$, so `continue_line_identity` applies the identity
theorem on the convex set $D$. Division now gives the asserted formula
wherever $\gamma_E$ is nonzero. If $\gamma_E$ vanished on a neighborhood
of any point in $D$, it would vanish throughout $D$, contradicting its
nonvanishing at $1/4$. The isolated zeros theorem therefore gives a
punctured neighborhood within $D$ on which division is valid. At a common
zero the analytic integral supplies the removable value of the expression.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §2.7,
printed pp. 55–57, (FE) and Lemma 2.7.2. The registered PDF
`agikms-2410-13504-v3-pdf` has SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
