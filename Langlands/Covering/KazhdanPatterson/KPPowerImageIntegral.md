# Normalized integrals on a finite-index image

`kpPowerImageIntegral` proves `KPPowerImageIntegralStatement`. Let $f:G\to H$ be a continuous homomorphism of compact groups with finite-index image, with $H$ Hausdorff and second countable. Give the groups arbitrary Borel Haar measures $\mu$ and $\nu$. If an integrable complex function $b$ vanishes off the image, then

$$
\frac{1}{\mu(G)}\int_G b(f(x))\,d\mu(x)
= [H:f(G)]\frac{1}{\nu(H)}\int_H b(y)\,d\nu(y).
$$

This applies to a power map on compact torus quotients and allows a nontrivial kernel.

## Derivation

Compactness makes the image closed and its finite index then makes it open. The pushforward onto this subgroup is Haar by surjectivity and finiteness of the source measure. The restriction of the target measure to the open subgroup is Haar as well. Haar uniqueness therefore gives $f_*\mu=c\,\nu|_{f(G)}$. Comparing total masses and using `Subgroup.index_mul_measure` gives $\mu(G)[H:f(G)]=c\nu(H)$. Change variables in the integral and use the support assumption to remove the restriction. Both total masses are positive and finite, so the normalized formula follows.
