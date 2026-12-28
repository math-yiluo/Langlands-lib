# The cone criterion for an ordered elliptic differential

Let $m>0$ and let $k$ be a strictly decreasing list of $m$ positive real numbers. Use the final plane of frequency zero. `EllipticClifford.alternating_cone` proves that `whittakerCovector m` belongs to the asymptotic cone of `signedOrbit (alternating m) k`.

## From the matrix limit to the functional

Write $H$ for the Cartan element with entries `extend (scaled k)`. For a spin element $g$, `frameCovector k g` is the Killing functional of $g\cdot H$. Invariance of the Killing form gives the required toral representative. Thus the column condition puts the functional in the corresponding signed orbit.

By `CartanDual.initial` the matrix of $-\mathrm i H$ is the diagonal matrix of normalized frequencies. The action on matrices is conjugation, and the inverse vector matrix is its paired transpose. Consequently the matrix of $g\cdot H$ is $\mathrm i$ times `frequencyForm k (vector m g)`.

By `realEllipticKilling`, evaluation of the functional at $T$ is the continuous matrix test
$$
M\longmapsto \mathrm i\,2m\operatorname{tr}(M\operatorname{matrix}(T))
$$
applied to that frequency form. Applying the same test to the lowering matrix gives the Whittaker covector by `dual_nilpotent`. This proves `frameCovector_limit` for all complex Lie algebra arguments.

## The sequence and the converse

Take $Q$ from `exists_special_moment` and $c_n=1/(n+1)$. Each matrix `stretch m` at $c_n$ times $Q$ is a special isometry with alternating columns. Lift these matrices by `covers`. Their frame covectors belong to the signed orbit, and scaling by $c_n$ gives the desired convergence by `stretch_limit` and `frameCovector_limit`. In particular convergence holds on the real form, as required in `asymptoticCone`.

For a complexified chart with signs $s$, assume $\rho^2=d$ with $\bar\rho=-\rho$ for even $m$ and $\bar\rho=\rho$ for odd $m$. `differential_cone_iff` proves that the real special orbit of its ordered differential satisfies the cone condition exactly when $s$ is alternating. Sufficiency uses `specialOrbit_differential_eq` and the sequence above. Necessity follows by `translate_inCone` and `align_of_translate`. For integral positive decreasing weights, `alternating_orbitFrame` now obtains `OrbitFrame` directly for every such alternating chart by `orbitFrame`.

This is a geometric criterion for the differential. The proof does not identify it with genericity of a representation.
