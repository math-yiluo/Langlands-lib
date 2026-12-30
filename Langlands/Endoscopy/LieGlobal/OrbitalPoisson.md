# Orbital Poisson summation on a Lie algebra

Let $G$ be connected reductive over a number field $k$ with finite Lie coordinates. Write $H=G(\mathbb A_k)^1$. For a rational vector $X$, let $C_X$ be its stabilizer in $H$ and $L_X$ the image of its rational stabilizer. Take a Schwartz–Bruhat function $f$ and its positive-character Fourier transform $\widehat f$ for a standard additive character and a nonsingular symmetric rational form invariant under the adelic adjoint action. The Fourier measure gives the rational lattice covolume one.

`OrbitalPoissonStatement` assumes `EllipticContributions` separately for $f$ and $\widehat f$. For either test $u$, whenever $u(\operatorname{Ad}(g^{-1})X)\ne 0$ for $g\in H$, the operator $\operatorname{ad}X$ is semisimple and for every rational $Y$ commuting with $X$ every rational eigenvalue of $\operatorname{ad}Y$ is zero.

For each test $u$ choose a family $(X_i)$ without repetitions up to rational conjugacy, covering all rational orbits that contribute a nonzero value (`CoversLieOrbits`). Additional classes are allowed. For any `LieOrbitalMeasures` on these classes the series

$$
\sum_i \operatorname{vol}(L_{X_i}\backslash C_{X_i})
 \int_{C_{X_i}\backslash H} u(\operatorname{Ad}(g^{-1})X_i)\,dg
$$

has sum $\int_{G(k)\backslash H}\Theta_f(g)\,dg$ for **both** tests, even with different choices of classes and measures. The volume and orbital measure use the same Haar measure on $C_{X_i}$. Each orbital integral converges absolutely and the volume is finite whenever the integrand takes a nonzero value. The volume in the formula uses `ENNReal.toReal`, which also handles extra classes with identically zero integrand. These conclusions for any given family and measures constitute `HasLieOrbitalExpansion`.

This is a derived form of the norm-one integration and Poisson steps in J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §10.9, p. 223 and §10.11, p. 230. It keeps the individual rational orbital terms before any regrouping by stable classes.
