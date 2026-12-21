# Comparing correction families

`CorrectionFamilyLaws` isolates a finite-root calculation from
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2, printed p. 186, and II.1.5, pp. 194–195. Use the
Euclidean realization, normalized bases and $\lambda=i\Lambda$ convention
of `Langlands.Stabilization.Local.Weighted.Correction`. Write $\rho$
for the modified projected sum and $\rho_0$ for the projection sum of
$\rho^{\rm Art}(\beta,u)\check\beta$ over the indivisible roots
restricting to the given root. Each chamber product uses $\lambda/2$.

The first assertion compresses the double product $r^{\rm Art}$ to
the single product for $\rho_0$. The second gives the identity on p. 195,

$$
r_{\tilde P}(\gamma,t;\lambda)
=c_{\tilde P}(\gamma,t;\lambda)\,
 r^{\rm Art}_{\tilde P}(\gamma,t;\lambda),
$$

with $c$ defined using $\rho-\rho_0$. The third evaluates all three
chamber products at the zero parameter. This is a normalization of the
individual factors, separate from evaluating the smooth extension of
the weighted sum with denominators $\theta_{\tilde P}$. These three
assertions are formal consequences of the exponential addition law
and linearity and make sense for arbitrary real inputs to `Real.log`.
Only positive bases have the indicated interpretation as powers.

The last assertion is a sufficient criterion for all three products to
be `(G,M)`-families in `Langlands.GMFamily.IsFamily`. Both projected sums
must be scalar multiples of the respective nonzero restricted roots.
A zero restriction occurs in no positive chamber set. The criterion is
motivated by the adjacent-chamber condition. Only roots on the line of
the wall normal change sign, and a parameter annihilating the normal
annihilates the corresponding coefficients. Smoothness is in the real
parameter $\Lambda$. The statement leaves the verification of the
root-line hypotheses for geometric data separate.
