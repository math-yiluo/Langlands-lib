# The parameter in the split rank-one normalization

In AGIKMS v3, pp. 24–25, the modified gamma factor in the normalizing scalar
is evaluated at zero on the twisted parameter. `parameterGamma` gives this
expression on the torus character in §2.7, p. 58. The following checks link
its argument to the convention in §2.6, pp. 48–49.

For $m(a)=\operatorname{diag}(a,a^{-1})$, `SL2.root_action` computes the
root $a^2$. Half the positive root is the character $a$, pairing to one
with the coroot $a\mapsto m(a)$. On the dual side `dual_weights` computes
both matrix products for $D=\operatorname{diag}(a,b)$ acting on $E_{12}$
and $E_{21}$ by conjugation. The positive line and the dual of the negative
line have weight $a/b$, the primitive ratio coordinate on the diagonal
torus modulo scalars. This explains the single twist by $s$.

`inducing_power` identifies the power in the inducing representation with
`normalizedAbsPowerCharacter` by matching absolute values and using the
complex power formula for a positive real base. `inducing_twist` then
identifies the actual inducing representations. For $\chi_s=|\cdot|^s\chi$,
`lFactor_twist` gives $L(z,\chi_s)=L(z+s,\chi)$ by invariance of the
conductor and the uniformizer value of the twist. Combining this with
`epsilon_normalizedAbsPower_mul_zero` gives `parameterGamma_eq`,

$$
\gamma_A(0,\chi_s,\psi)=\gamma_A(s,\chi,\psi).
$$

This is an equality of the explicit expressions, with their common Lean
convention for division by zero. It does not assign analytic values at poles.
The corresponding normalized operator is defined in `SL2Normalization`.
