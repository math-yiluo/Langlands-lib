# The local coefficient on the full SL₂ principal series

The theorem `Langlands.Endoscopy.SL2.coefficient` proves `CoefficientStatement`,
the $p$-adic case of AGIKMS v3,
§2.7, Proposition 2.7.3, pp. 58–59 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
Write $J$ for the intertwiner with the inverse pinned lift, $\Omega$ for
the Jacquet integral with phase $\psi(-b)$ and $\Omega^{\rm st}$ for
`stableOmega`. The inducing character $\chi$ is unitary and the measure is
self-dual for $\psi$. The coefficient $\gamma(s,\chi,\psi)$ multiplies the
functional on the **target** of $J$.

## From the test calculation to all sections

On $0<\Re s<1$, absolute convergence of $Jf(g)$ at $g=1$ implies absolute
convergence of $\Omega(f)$ since the phase has norm one. The Jacquet
continuation therefore satisfies $\Omega^{\rm st}(f)=\Omega(f)$. Let $t$
be the shift chosen by `exists_shift` in `stableOmega` and put
$D_t f(g)=f(g)-f(g n(t))$. Integrability at $g$ and $g n(t)$ gives
$D_t(Jf)=J(D_t f)$ by subtraction under the integral. By `JacquetStatement`,
$D_t f$ is a chart test, and the Fourier transform of its chart restriction
is supported away from zero. Applying `TestSectionStatement` to that test gives

$$
\gamma(s)\Omega^{\rm st}(Jf)
 = \frac{\gamma(s)\Omega(J(D_t f))}{1-\psi(t)}
 = \frac{\Omega(D_t f)}{1-\psi(t)}
 = \Omega(f).
$$

Here $\psi(t)\ne 1$. This computation uses the stable functional at the
target even when the original target integral on $Jf$ need not converge.
The section $v_s$ from `unitTest` has $\Omega(v_s)=1$ on the strip, so
$\Omega^{\rm st}(Jv_s)\ne 0$. Comparing on this section proves uniqueness
of the scalar at each point of the strip.

## Specialization and meromorphic germs

Let $f_s$ be a holomorphic family. Write $L(s)=L(s,\chi)$,
$D(s)=L(1-s,\chi^{-1})$ and $J_0(s)$ for `regularizedJ`.
`ContinuationStatement` makes $z\mapsto J_0(-z) f_{-z}$ a family for
$\chi^{-1}$. Applying Jacquet analyticity and composing with $s\mapsto -s$
shows that both

$$
A(s)=\Omega^{\rm st}(f_s), \qquad B(s)=\Omega^{\rm st}(J_0(s) f_s)
$$

are entire. The evaluation on `continuedJ` is $L(s)B(s)$ by homogeneity of
`stableOmega`, proved directly from its integral. On the strip `continuedJ`
agrees with $J$, and `tateStrip` gives regularity of both Euler factors.
Substitution of $\gamma=\epsilon D/L$ and cancellation of the two nonzero
values give

$$
\epsilon(s)B(s)=D(s)^{-1}A(s).
$$

The epsilon factor is entire by `epsilonAt_differentiable`. The reciprocal
Euler factor is either constant one or an entire Euler denominator. The
identity theorem extends the cleared equality from a neighbourhood of
$1/2$ to the plane. By `FamilyStatement` any section at a given parameter
belongs to such a family, so the equality holds on that section as well.

Finally $L B$ and $\epsilon D/L$ are meromorphic. Applying
`LocalCoefficientGerm.continueOn` to the equation $\gamma(LB)=A$ near
$1/2$ gives the equation in every punctured germ. For the family $v_s$ the
entire source evaluation equals one on the strip and hence everywhere.
`LocalCoefficientGerm.unique` applied to this family identifies every other
coefficient with $\gamma$ in each punctured germ. This last comparison
leaves the assigned values at poles unrestricted.
