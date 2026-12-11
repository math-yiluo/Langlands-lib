# Left convolution by a smooth kernel on the norm-one group

`leftKernelSmoothing` convolves a real function on the norm-one group
on the left by the restriction of a kernel on the ambient real algebra.
The defining integral places the group variable in the kernel. Inversion
and right invariance of Haar measure move it into the input function and
give the usual left convolution formula. The product of the two compact
supports bounds the support of the convolution.

For a smooth ambient kernel and a continuous compactly supported input,
the defining integral extends to the ambient algebra as a smooth function.
Its integrands form a `SmoothCompactFamily`. The group exponential charts
then give smoothness in the sense used by `schwartzSpace`.

The flow of a right invariant derivative is left multiplication by an
exponential. In the defining integral this places the derivative on the
ambient kernel, giving `leftKernelDerivative`. The first derivative
formula for `SmoothCompactFamily` gives the ambient derivative as an
integral. Evaluating it on the tangent of the exponential path gives the
invariant derivative formula. The kernel derivative is smooth and its
support is contained in the support of the kernel.
