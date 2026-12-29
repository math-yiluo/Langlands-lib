# The contribution of one critical point

`one_patch` combines the analytic facts in `StationaryPatches` with a Gaussian integral identity supplied for compact open subgroups containing a sufficiently large ball relative to the frequency. The result allows an integrable function agreeing with the character on the critical part of the neighborhood. This formulation accommodates a cutoff elsewhere on the orbit.

Shrink the chart inside a prescribed neighborhood until the norm of the gradient equals the norm of its differential and the phase has cubic error after subtraction of the constant and quadratic terms. The open image of this smaller domain is fixed. For small $r$, its intersection with the gradient cutoff is exactly the image of `band` because that subgroup lies in the smaller domain.

Write $J=\max(1,\|D\|)$ for the bound on the linearized gradient. Choose $C$ at least the Gaussian threshold times $J^2$. For $\|a\|r^2=C$, the ball of radius $r/J$ inside the subgroup suffices for the Gaussian identity. Once $r$ is small enough for this fixed $C$, the cubic error disappears under the character. Restricting the chart measure identity then gives the product of the chart factor, the Gaussian integral and the character at the centre.
