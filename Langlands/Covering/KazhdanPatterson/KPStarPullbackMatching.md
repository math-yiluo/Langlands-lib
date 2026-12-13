# Central matching from the pullback along the corrected star map

`KPStarPullbackMatchingStatement` gives a sufficient condition for `AreKPCentralAverageMatching`, the central orbital matching condition used in the trace comparison. Let $F$ be a characteristic-zero nonarchimedean local field containing a primitive $n$-th root of unity, with $r,n>0$. Use the cover obtained by the determinant twist with parameter $c$ and the Hilbert symbol or its inverse. Assume the diagonal torus formula and a local splitting, and use Borel measures. Write $x^*$ for `kpTwistedStarMap` and $\Delta$ for `kpWeylDiscriminantFactor`.

For every Haar measure on $F^\times$ there is a Haar measure on the covering centre with the following property. Take a faithful coefficient character $\epsilon$, a linear central character $\omega$ with open kernel, and a continuous compactly supported function $\tilde f$ on the cover vanishing unless the projected determinant is an $n$-th power. Suppose $f$ on $GL_r(F)$ satisfies

$$
\Delta(x^n)\sum_{a\in\mu_n(F)} \tilde f(\iota(a)x^*)\epsilon(a)=\Delta(x)f(x)
$$

whenever $x^n$ is regular semisimple. Then the central averages of $f$ and $\tilde f$ satisfy the Hecke orbital identity at every such $x$ for every covering central character compatible with $\epsilon$ and $\omega$. This criterion leaves the regularity and compact support of $f$ to be checked separately for applications requiring a test function.

## Proof

`kpStarPullbackMatching` takes the measure from `kpCoefficientScalarMeasure`. For a compatible covering character $\eta$, the function $z\mapsto\tilde f(zx^*)\eta(z)$ on the centre is continuous because compatibility implies that $\eta$ has open kernel. Its support is compact by closedness of the translated centre. Where this function is nonzero, the determinant of the projection of $z$ is an $n$-th power since $x^*$ projects to $x^n$. The central scalar criterion `exists_scalar_power_of_mem_center_of_det` therefore puts $z$ in the image of the coefficient and scalar-power homomorphism.

The measure formula now writes the covering average as an integral over field units with a finite coefficient sum. The scalar covariance of the star map, using `kpStarSignScalarLaw_of_regular_pow` in even degree, identifies the integrand after multiplication by $\Delta(x^n)$ with $\Delta(x)f(tx)\omega(t)$ by the hypothesis at $tx$. Both discriminant factors are unchanged by scalar multiplication. This gives the pointwise identity for central averages.

Finally `kpHeckeIntegralIdentity_of_pointwise` applies the pointwise identity at each conjugate determined by a representative of the centralizer quotient. Conjugation preserves both discriminant factors and conjugates the corrected star by the section value. Integrating gives the required identity.
