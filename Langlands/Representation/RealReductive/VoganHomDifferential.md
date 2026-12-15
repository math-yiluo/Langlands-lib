# Differentiation on the finite vectors of a Hom representation

Let $\rho$ and $\sigma$ be complex representations of a group $K$ on $V$ and
$W$. On linear maps $f:V\to W$ the action is
$k\cdot f=\sigma(k)f\rho(k^{-1})$. For a curve $\gamma$ through the identity
suppose the source action along $\gamma^{-1}$ and the target action along
$\gamma$ have derivatives $X,Y$ at zero, tested against all algebraic linear
functionals. If the source has finite-dimensional orbit spans and $f$ has a
finite-dimensional orbit span, `hasDerivAt_linHom` proves that the same test
on the Hom representation gives `homDifferential` at $f$, namely
\[
   Y\circ f+f\circ X.
\]
The sign for inversion is included in $X$. For a topological group with
continuous inverse, `continuous_linHom` gives continuity of all orbit
coefficients of $f$ when both representations have continuous coefficients
and finite-dimensional orbit spans.

These are internal consequences of the product rule and finite-dimensional
duality. On the orbit span enlarged by the proposed derivative, evaluations
$f\mapsto l(f(x))$ separate points. They span its dual by
`FiniteDimensional.mem_span_of_iInf_ker_le_ker`. For such evaluations expand
$\rho(k^{-1})x$ in fixed vectors with linear coefficient functionals using
`exists_orbit_expansion`. The scalar product rule gives the two terms above,
identifying the source term by uniqueness of derivatives. The continuity
argument uses the same expansion on the orbit span alone.
