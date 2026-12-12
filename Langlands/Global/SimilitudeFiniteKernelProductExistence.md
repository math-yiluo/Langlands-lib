# Existence of finite adelic kernel Haar products

Suppose the product of the local Haar masses of the kernel order levels
converges to a positive finite value \(M\). Normalize finite adelic kernel
Haar by giving its order cylinder mass \(M\). Then
`isTamagawaFiniteProduct_finiteKernelOrderHaar` gives the cylinder formula
of `KottwitzGlobal.IsTamagawaFiniteProduct` with convergence factors and
residue equal to one. The measure `finiteKernelTraceProductHaar` uses
the infinite product of the order masses as its normalization, which
equals \(M\) under this convergence hypothesis.

The proof applies `measure_finiteLocalKernelCylinder_mul_prod` to the finite
set of places where the local compact open sets differ from the order
levels. Mathlib's `HasProd.congr_cofinite₀` multiplies the product limit by
the ratio of the two finite products of local masses. The denominator is
positive and finite because each order level is a nonempty compact open
subgroup. Cancellation in the relative cylinder identity identifies the
modified product limit with the adelic cylinder mass.
