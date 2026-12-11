# Right convolution by a smooth kernel on the norm-one group

Inverting the input and output of left convolution defines right
convolution. The resulting average evaluates the input at `g * y` with
weight given by the kernel at `y`. Inversion preserves continuity and
compact support. In the exponential chart, inversion sends the direction
`X` to `−Ad(g) X` at `g⁻¹`, so it also preserves smoothness.

Left invariant differentiation follows the path `g exp(tX)`. Inversion
changes this to `exp(−tX) g⁻¹`, so the left convolution derivative formula
transfers the derivative to the right kernel with direction `−X`.

The left and right convolution operators commute. Their composite averages
the input at `y⁻¹ * g * z`. The product of the two compact kernel supports
bounds the support in the integration variables. Fubini exchanges their
order of integration.
