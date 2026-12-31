# Orbital Poisson summation under projected elliptic support

Let $G$ be a connected reductive group over a number field $k$, with finite Lie coordinates. Write $H=G(\mathbb A_k)^1$ and let $f$ be a Schwartz–Bruhat test on the adelic Lie algebra. Use a standard additive character and an invariant, symmetric, nonsingular rational Gram matrix for the positive-character Fourier transform $\widehat f$, with rational covolume one.

`HasEllipticProjection` on a test $u$ requires a field extension $K/k$ of characteristic zero and a $k$-algebra homomorphism $\pi:\mathbb A_k\to K$ such that every $y$ with $u(y)\ne 0$ maps to a Lie vector of $G_K$ satisfying `HasEllipticCentralizer`. Its full centralizer is represented by a torus with anisotropic schematic image in an adjoint quotient. The hypothesis uses `projectedLie`, so the identification after scalar extension is fixed. A place projection is the intended application.

`SupportedPoissonStatement` assumes this condition for $f$ and $\widehat f$, allowing independent projections. For each $u\in\{f,\widehat f\}$ it gives `HasSupportedOrbitSum` with the same value

$$ s=\int_{G(k)\backslash H}\Theta_f(g)\,dg. $$

More explicitly, there is a countable family $(X_i)$, one representative of each rational conjugacy class on which $u(\operatorname{Ad}(g^{-1})X)$ takes some nonzero value for $g\in H$. Each representative has such a value and has torus centralizer over $k$. With $C_i$ its stabilizer in $H$ and $L_i$ the image of its rational stabilizer, there exist compatible measures as in `LieOrbitalMeasures` for which

$$ \sum_i \operatorname{vol}(L_i\backslash C_i)
  \int_{C_i\backslash H} u(\operatorname{Ad}(g^{-1})X_i)\,dg = s. $$

The series converges, each orbital integral is absolutely convergent, and each covolume is positive and finite, encoded by positivity of its `ENNReal.toReal`. The countable family can be empty. A nonzero integrand value allows cancellation in the integral.

This derived statement combines support, convergence and Poisson summation from J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §10.8, p. 220, §10.9, pp. 223–224 and §10.11, p. 230, at the level of rational classes. The formulation separates the two projected support conditions from construction of the tests.
