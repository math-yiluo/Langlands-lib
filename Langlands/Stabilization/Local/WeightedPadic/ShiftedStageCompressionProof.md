# Compressing the shifted twisted test action

`shiftedStageCompression` uses the evaluation isomorphism of `twistedStages`
at outer parameter zero. `StageCompression.fixed` restricts it to the full
fixed spaces of the two blocks. The common compact subgroup determines this
map by the prescribed evaluation formula.

To keep this identification as the outer parameter $s$ varies, `shifted_mem`
checks the covariance of the evaluated section itself. The outer inducing
factor at $s$ is its value at zero times the phase at the intermediate height.
The height kills the inner radical, and its value on the smallest Levi is the
linear projection of the smallest height. The dual projection thus changes
the composite parameter from $\nu$ to $\nu+\mathrm{pull}(s)$. The radical
product decomposition and the translation law of the inner model give the
section law for the composite parabolic.

In `integrated_shift` the identity on the compact subgroup now implies the
identity of sections. Right translation gives equivariance for the ordinary
actions. Evaluate the twisted actions using the same right coordinate in the
ambient twisted space. By the inner model's formula at the origin and the
product of the two modulus factors, the only extra scalar is
$\mathrm{phase}(e(H_M(j_Q(1))),s)$. The smallest height at one is zero.
Equivariance of the ordinary integrated action then gives the same scalar for
the integrated twisted action.

Finally transport the given factorization of the composite test action by
the section isomorphism on the input and the inverse fixed-space isomorphism
on the output, multiplying by this scalar. Uniqueness of the restriction and
induced action makes the resulting factorization valid for every permitted
choice. Restricting the inputs to the fixed block gives the asserted identity.
