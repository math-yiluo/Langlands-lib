# The boundary for an equivariant homomorphism

For an equivariant homomorphism \(f:A\to B\) of commutative groups with a group \(\Gamma\) acting, `KernelCocycleQuotient` expresses the first cohomology boundary on the fixed subgroup \(B^\Gamma\). It assumes \(f\) is onto and that every crossed cocycle in its kernel has a primitive in \(A\). The conclusion identifies \(B^\Gamma/f(A^\Gamma)\) with the quotient of the kernel cocycles by the kernel coboundaries.

The boundary convention is \(x/\sigma(x)\) for a lift \(x\) of a fixed element. This choice is the usual multiplicative coboundary of \(x^{-1}\). The statement follows from the low-degree cohomology sequence of \(1\to\ker f\to A\to B\to1\), applied to the crossed cocycles `groupCohomology.IsMulCocycle₁`. The formula on lifts is included to fix the sign used for the relative local invariant in Clozel, *Duke Mathematical Journal* 61 (1990), §6, pp. 289–290.
