# Weil masses of sets over an open homomorphism

Let \(f:G\to D\) be a continuous open homomorphism and let \(K=\ker f\).
In `OpenImageKernelWeilData` the quotient measure on \(K\backslash G\)
pushes forward to the restriction of the target measure to the range of
\(f\). The induced map from the quotient to the range is injective, so the
quotient image of an open set \(A\) has mass \(\mu_D(f(A))\).

`HasConstantFiberMass` requires every kernel fiber through a point of \(A\)
to have the prescribed mass. `measure_eq_mul_of_constant_fiber_mass`
substitutes the target image mass into the constant-fiber formula of
`QuotientFiberMass`. For \(A=UC\), with nonempty
\(U\subset K\) and \(f\) injective on \(C\), the fiber over \(kz\) for
\(k\in U\) and \(z\in C\) is the inverse image of \(U\) under right
multiplication by \(k\). Right invariance gives this fiber mass \(\mu_K(U)\).
The image of \(UC\) is \(f(C)\).

For an open subgroup \(J\), the open-subgroup formula of `QuotientFiberMass`
gives the factors \(\mu_K(J\cap K)\) and \(\mu_D(f(J))\).
