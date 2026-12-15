# Spherical transform of a correlation

`sphericalTransform P μ f s` integrates $f$ against the one-place spherical coefficient from `KPArchWaveAverage` at frequency $s$. For normalized compact measure $dk$ and section $B(k,g)$, `sphericalTransform_correlation` evaluates this transform on the ordinary correlation of $f$ as
$$ \int \left|\int f(g) B(k,g)\,d\mu(g)\right|^2\,dk. $$

The proof uses `correlation_apply` and `spherical_pair`. The resulting triple integrand is
$$ \overline{f(a)} f(ag)\overline{B(k,a)}B(k,ag). $$
If $D$ is the closed support of $f$, then $a\in D$ and $g\in D^{-1}D$ wherever the integrand is nonzero. Joint continuity and compactness give integrability both on the product and at each fixed $k$. Fubini moves the compact average outside. Left invariance of $\mu$ changes variables from $g$ to $ag$ and the remaining integrals give the squared modulus.

`integral_sphericalTransform_correlation` then applies height Plancherel to obtain integrability in frequency. Integration with respect to Lebesgue measure gives `placeMass P μ (unitaryLaw P) f`. This calculation relates the quadratic mass to the linear spherical transform of the correlation appearing in the ordinary archimedean kernel.
