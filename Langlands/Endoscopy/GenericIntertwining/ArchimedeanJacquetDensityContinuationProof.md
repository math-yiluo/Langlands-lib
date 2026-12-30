# Projecting a variable Jacquet density onto the convergent forms

`jacquetDensityContinuation` proves `JacquetDensityContinuation`.
Let \(H\) be the subspace of algebraic inducing forms for which the
Jacquet integrands are absolutely integrable for all smooth sections
throughout the specified common cone. Choose a linear projection onto
\(H\) along an algebraic complement.

Apply the projection to the form \(K(y,1)\). For each flat profile the
resulting scalar integral on the common cone is holomorphic along every
parameter line. The proof uses induction on the span of functions
\(y\mapsto a(y)\eta\) in `HasJacquetDensity`. For one term, the projected
form is fixed apart from the scalar \(a(y)\). The fixed form belongs to
\(H\), so `Flat.analytic_jacquet` applies on the open preimage of the
cone, and multiplication by \(a\) preserves analyticity. Addition uses
absolute convergence for both summands. This argument requires no
continuity of the projection.

For sufficiently deep \(x\), the density formula and the group
Whittaker law give the hypotheses of `jacquetDensityRigidity`. The
kernel is constant in the cell variable on smooth vectors, and its
value at the identity obeys the inducing character law. If the latter
form is nonzero on smooth vectors, `DerivedJacquetCone` puts it in
\(H\). Otherwise every integrand vanishes by `smooth_eval`. Thus the
projection fixes \(K(y,1)\) at these exponents. Increasing the depth
once more absorbs the fixed shift via `exists_cone_sub`. Evaluating
the projected integral at \(y=x+\delta_j\) now gives the original
functional on the transported profile as required.
