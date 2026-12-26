# The modified integral on Arthur's perturbation data

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2 (2), pp. 185–189, and II.1.5 (1), pp. 194–196,
use the same perturbed orbital integrals. The correction factors
change. The notation below uses $\gamma=u\eta$ for the point `p`
with Jordan data `J` and $t$ for coordinates of the central multiplier.

`ArthurData` supplies the embedding, all the larger Levi heights and
the torus map `cen`. `ArthurCorrection` supplies the centralizer
root model, rank-one tests, and the image of $u$ in the geometric
Levi. In the split calculation `splitAt` applies `modifiedRhoSplit`
to these tests, as in II.1.4, pp. 191–193. In general use the vector
$\rho(\beta)=\rho^{G_\eta}(\beta,u)$ on the roots of $A_{M_\eta}$
after descent. `HasArthurSums` is II.1.4 (2) on the indivisible roots,

$$
 \sum_{n\ge1,\ n\beta\in\Sigma}\rho(n\beta)
 =\rho^{\rm Art}(\beta,u)\check\beta.
$$

The split formula requires the root groups and tests over the
splitting field. The sum condition on relative roots alone need
not determine every descended vector.

In `modifiedFamily` the coefficient at $\alpha$ is the sum of the
orthogonal projections of $\rho(\beta)$ over $\beta$ restricting to
$\alpha$. For positive restricted roots of a chamber the factors are

$$
 \exp\!\left(\frac i2\Lambda(\rho^{\tilde G}(\alpha,\gamma))
 \log|\alpha(t)-\alpha(t)^{-1}|_F\right).
$$

The absolute value is residue normalized. `exponentDifference` subtracts
the projected Arthur coefficients, indexed only by indivisible roots.
The comparison is in the order modified divided by Arthur.

`modifiedSum` evaluates

$$
 \sum_{\tilde L\in\mathcal L(\tilde M)}
 r_{\tilde M}^{\tilde L}(\gamma,t)\,
 J_{\tilde L}^{\tilde G}(\operatorname{cen}(t)\gamma,\omega,f).
$$

`leviCorrection` takes the chamber value at zero.
`TraceFormula.Local.ArthurData.perturbedJ` uses the square root of the
ambient discriminant of $\operatorname{cen}(t)\eta$, the character
$\omega(g)$ and the larger Levi weight on the quotient by the
embedded neutral Levi centralizer of $\gamma$. The same `OrbitMeasure`
is used throughout. `modifiedJ` takes the limit at one off all the
restricted root walls. Its interpretation as an integral in the
general case requires convergence. `modifiedAlmostJ` uses the compact
slice at the height of the embedded point as in II.1.6, p. 197.
