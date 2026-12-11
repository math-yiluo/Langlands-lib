# Hilbert–Schmidt bounds for continuous operator-valued kernels

`continuousOperatorKernelRow` evaluates the continuous output profile
at a fixed first kernel argument. Its adjoint applies the adjoint of
each entry in that row to the input vector and takes the resulting
\(L^2\) class. The adjoint formula follows from the integral expression
for the \(L^2\) inner product.

On a compact probability space, a uniform bound on the squared norms
of the adjoint entries summed over finite subsets of a Hilbert basis
bounds the adjoint row operator by integration. The Hilbert–Schmidt
product trace identity gives the same bound for the row operator.
Integrating the row bound over the first argument yields
`isHilbertSchmidt_continuousOperatorKernel`.
