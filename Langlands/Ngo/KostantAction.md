# Principal dilation and contraction

This module derives the scaling formulas for the translated family used in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.2, p. 9. Write $f$ for `principalMinus p`, let $c_i$ have nonnegative principal grades $h_i$, and let $v_i$ have grade zero. The family over a test algebra has points
$$
f+\sum_i a_i c_i+\sum_i b_i v_i.
$$
The vectors on the right are extended from the ground field. `map_family` expresses naturality in the test algebra. The definition of $f$ puts it in grade $-1$, including the fallback case where it is zero.

By `principalGrade_eq_weightSpace_positiveGm` the adjoint action of the positive cocharacter at a unit $t$ multiplies a vector of grade $n$ by $t^{sn}$, where $s$ is the positive scale of the pinning. Composing with multiplication by $z=t^s$ fixes $f$ and scales $a_i$ by $z^{h_i+1}$ and $b_i$ by $z$. If an invariant scales with ordinary degree $d$, its value on this transformed point is multiplied by $z^d$.

For the contraction formula, use the inverse cocharacter alone. It takes $f+\sum b_i v_i$ to $t^s f+\sum b_i v_i$ without changing any invariant. `extend_X` embeds $A[t]$ in the Laurent polynomial algebra so these identities for units can be applied to the indeterminate. Injectivity gives polynomial identities back over $A[t]$. At $t=0$, positivity of $s$ yields `contract`, which removes the lowering term on the toral family. For the dilation formula `family_homogeneous` applies `weighted_of_scale` to deduce weighted homogeneity whenever the parameter polynomials have the indicated weights.
