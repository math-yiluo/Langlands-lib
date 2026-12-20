# Reflection and the continued Jacquet functional

AGIKMS (arXiv:2410.13504v3), §2.1, Lemmas 2.1.4–2.1.5, use conjugation by
$\epsilon$ to relate the two connected summands. The implementation performs
this change of variables on the full induced representation, where the
translation by $\epsilon$ is already defined. Both resulting projected
functionals use the same connected inducing representation.

`Component.CellSymmetry` records the involution, preservation of the character,
commutation with the chosen long representative and stability of the Jacquet
integration group. Assume also $\epsilon\in M$. Conjugation by $\epsilon$
is an involution of the integration subgroup. When that subgroup is locally
compact and its Haar measure is regular, `preserving` uses the square of the
Haar character to prove preservation of the measure. In `integrand`, right
translation by $\epsilon$ and this conjugation insert $\epsilon$ at the left
of the argument of the section. Covariance gives $\pi(\epsilon)$, since the
half-modulus there is one. `integral` identifies both absolute convergence and
the value by measurable change of variables.

Let $T$ project the restricted Levi representation to $\sigma$, and write $p_T$
for `Component.project`. Suppose
$\omega=\omega_1\circ T+\omega_2\circ T\circ\pi(\epsilon)$.
`expand_integral` adds the two projected integrals using `project_integral`.
For families on a complex line assume this decomposition throughout, with fixed
underlying projection, $\epsilon\in K$ and the three `Continues` hypotheses on
a common domain and common integration region. `expand_zero` proves for every
section at zero
$$
\Omega_0(f)=\Omega_{1,0}(p_T f)+\Omega_{2,0}(p_T(I_P(\pi_0)(\epsilon) f)).
$$
Indeed the right translate of a flat lift is flat, both projections are flat,
and analytic uniqueness applies to the sum. This step requires the symmetry
of the chosen representatives and measures as specified above and does not
require a uniqueness assertion for Whittaker functionals on the full group.
