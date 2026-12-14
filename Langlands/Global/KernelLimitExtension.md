# Extending limits of weighted integrals from compact tests

`HasSmallTail f g` means that for every $ε>0$, the absolute value of $f$ is at most $εg$ off some compact set. On a regular locally compact space, a continuous $f$ with this property for a nonnegative $g$ can be approximated by a continuous compactly supported $h$ with $|f-h|≤εg$ everywhere. Multiply by a continuous compactly supported cutoff taking values in $[0,1]$ and equal to one on the compact set.

This observation gives a limit criterion for the comparison of a measure $ξ$ with weighted integrals against $μ$. Suppose the scaled integrals $m\int h w_i\,dμ$ converge to $\int h\,dξ$ for all continuous compactly supported $h$, and $\int f w_i\,dμ$ converges to $v$. Suppose also $f,g$ are integrable for $ξ$ and $g|w_i|≤A_i$ with $\int A_i\,dμ$ converging to $M$, under the integrability hypotheses in `integral_eq_of_kernel_limit`.

For the approximating $h$, the difference between $\int f\,dξ$ and $mv$ is bounded in norm by $ε(\int g\,dξ+|m|M)$. The first term bounds the cutoff error for $ξ$. The second follows by passing the kernel estimate to the limit. Letting $ε$ decrease to zero proves equality. This argument is derived for extending a geometric kernel limit to rapidly decreasing tests.
