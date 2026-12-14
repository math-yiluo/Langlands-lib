# Extracting a square-integrable lift from a finite trace comparison

`kpFiniteTraceLift` proves `KPFiniteTraceLiftStatement`. Let $F$ be a nonarchimedean local field of characteristic zero containing a primitive $n$th root of unity. Use either orientation of the Hilbert pairing, an integral determinant parameter $c$, Steinberg characters with inverse pairing as defect, central Steinberg kernels and local splitting data in all ranks. Fix a faithful coefficient character and a positive rank $r$.

For any Haar measures on $F^\times$ and the cover, there are Haar measures on the linear group and the cover center with the following property. Take an irreducible square-integrable linear representation $\pi$ with scalar character $\omega$ having open kernel and trivial restriction to $\mu_n$. Let $(L_i)$ be a finite family of genuine irreducible admissible smooth representations with a common unitary central character. Assume that

$$
\sum_i \Theta_{L_i}(\tilde f) = |n|^r \;\mathrm{kpCharacterLiftConstant}(F,r,n,c)^{-1}\,\Theta_\pi(f)
$$

for every pair matching under central averaging for $\omega$ with $\tilde f$ nonzero only above regular semisimple elements of determinant in $(F^\times)^n$. Then some $L_i$ is square integrable modulo the center for every quotient Haar measure and satisfies `IsKPCharacterLift` for $\pi$. Repetitions in the finite family are allowed.

This is a consequence of the local character and elliptic norm comparisons. `kpFiniteTraceCharacter` gives the measures and converts the trace identity to values at regular powers. Cancelling $|n|^r$ gives the hypothesis of `kpFiniteCharacterDiscrete`, so all the terms are square integrable. `kpTraceClasses` groups equivalent representations. Applying the same trace-to-character conversion to the grouped identity gives the elliptic comparison for inequivalent representatives. By `kpEllipticComparisonNorm` the squared norms of their coefficients sum to one. Each coefficient counts a nonempty fiber of the grouping map, so there is one class with coefficient one. Its representative satisfies the required identity at all regular powers.
