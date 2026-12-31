# Lie Poisson sums over stable and rational classes

Let $G$ be a connected reductive affine group of locally finite type over a number field $k$. Use finite rational Lie coordinates, an invariant invertible symmetric rational Gram matrix and a standard additive character of $\mathbb A_k/k$. For an adelic Lie Schwartz–Bruhat function $f$, suppose $f$ and its positive-sign transform $\widehat f$ each satisfy `HasEllipticProjection`. The two projections may differ.

For either test $h$, `contributing h` consists of those $X\in\mathfrak g(k)$ for which $h(\operatorname{Ad}(g^{-1})X)\ne 0$ for some $g\in G(\mathbb A_k)^1$. All these vectors satisfy `RegularTorus`. There is a countable choice of stable bases among them, one per orbit over $\bar k$ meeting this set.

More generally, take any set $P$ of regular torus vectors containing `contributing h` and any stable bases $r_i$ in $P$. Within each stable class take **all** rational classes $c$, with representative $v_{ic}$ given by `classVector`. These representatives are regular and admit compatible `LieOrbitalMeasures`. For every such collection of measures, `StablePoissonStatement` gives

$$
\sum_i \sum_{c\in\mathrm{LieClasses}(\bar k,r_i)}
  \mathrm{vol}(L_{ic}\backslash C_{ic})\, J(v_{ic},h)
 = \int_{G(k)\backslash G(\mathbb A_k)^1} \theta_f(z)\,dz .
$$

Here $C_{ic}$ is the stabilizer in the norm-one group, $L_{ic}$ its principal rational subgroup, and $J$ the integral over the left quotient by $C_{ic}$ with inverse conjugation. The stabilizer measure used in the volume and in forming the orbital quotient is the same. Volumes enter by `ENNReal.toReal` and are positive and finite for contributing representatives. For any other representative the integrand is identically zero. Each orbital integral converges absolutely, and both levels of the sum converge as unordered sums. The right side uses the original $f$ also when $h=\widehat f$.

This derives the grouping by stable classes for one group in J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §10.8, p. 220 and §10.9, pp. 223–224, together with the Poisson equality in §10.11, p. 230. The volume remains individual to each rational class. Identifying a common Tamagawa factor and comparing inner forms are separate steps.
