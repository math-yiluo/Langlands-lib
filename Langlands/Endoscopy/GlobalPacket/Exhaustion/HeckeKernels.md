# Approximation at ordinary Hecke levels

`HeckeKernelsStatement` is an internal analytic input for discrete spectrum detection and comparison. Arthur, *The Endoscopic Classification of Representations*, §1.5, pp. 45–46, and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, Theorem 2.5.2, pp. 34–35, motivate the use of Hecke actions on the discrete spectrum. The approximation assertion here is a separate derived statement.

Let $G$ be an affine group scheme over a number field, locally of finite type and smooth of relative dimension $d$. Use Haar measure on $A=G(\mathbb A)$ and Hecke data with identity twist and trivial central subgroup. Given `HeckeLevelsStatement`, the assertion has two parts.

* For every smooth adelic test $h$ in `IsAdelicTestFunction` and every $\epsilon>0$, some $f$ in the Hecke module satisfies $\int_A |f(x)-h(x)|\,dx<\epsilon$. The definition of the test includes compact support and open finite translation invariance on both sides. The Hecke bound also controls coefficients of the translates at infinity by a finite dimensional space.
* `LevelTest` pairs a finite set of finite places with a test in the intersection of the Hecke module at that level and the locally symmetric module. For any compatible level family, using identity symmetries, these pairs satisfy `ApproximatesLocalKernels`. For every prescribed finite set, open identity neighbourhood and positive tolerance one can enlarge the set and find a test at the enlarged level within that tolerance in $L^1$ of a nonnegative real kernel of integral one supported in the neighbourhood.

Only the comparison kernel has the stated sign, normalization and small support. Positivity of the integrated Hecke operator, the restricted tensor condition of `AllowedTest`, and invariance under nonidentity outer automorphisms would require further arguments.
