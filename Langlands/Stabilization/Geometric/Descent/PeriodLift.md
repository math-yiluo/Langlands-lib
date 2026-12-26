# The test projection on a height slice

Arthur, *A stable trace formula I*, §2, pp. 24–25, integrates
\(f^1(zx)\zeta(z)\) over the central translates with height zero.
The construction here uses the finite set of places of *A stable trace
formula II*, §2, pp. 22–23. The source test has the rank-zero central
datum. The target test has the given central torus and character.

`height_one_iff` uses injectivity of the map on real character duals
for a central torus to identify the kernel of the ambient height on
central points with \(Z_S^1\). If \(t\) corrects the height of \(x\),
`height_slice` shows that all the corrections are uniquely of the form
\(zt\) with \(z\in Z_S^1\). `shift` is multiplication by the embedded
point on a height domain, and `corrected` places \(tx\) in the domain
for the trivial datum.

`LiftVolume` specifies a Haar measure on \(Z_S^1\) compatible with the
given measure on the quotient by the diagonal units. Its compatibility
condition is the integration formula for compactly supported continuous
functions with counting measure on the diagonal image. It includes
summability of each periodization. The measures and this condition are
inputs.

`slice` evaluates \(f^1(ztx)\zeta_S(zt)\). By `slice_mul`, replacing
the correction by \(at\) translates the integrand by \(a\).
`change_correction` applies left invariance of Haar measure.
`Projects` requires a correction at each point and an integrable slice
giving the target value for every correction. `Projects.unique` uses
surjectivity of the global component labels to show that this determines
the target test. Existence of a lift for an arbitrary test is separate.
