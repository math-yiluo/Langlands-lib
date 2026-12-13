# Infinitesimal adjoint invariance across the singular set

Suppose $T$ is an infinitesimally adjoint invariant distribution on an open subset $A$ of a finite-dimensional real Lie algebra. Let $v$ be locally integrable on $A$ for a Borel measure, vanish at singular points and represent $T$ on tests supported in the regular set. Then `isInvariantUnderLinearFields_of_regularRestriction` proves that the distribution of $v$ on $A$ is itself infinitesimally adjoint invariant.

The proof uses the invariant function $D$ given by `realAdjointDiscriminant`. The cutoff `realAdjointRegularCutoff` is
$$
  c_n(y)=s\bigl(nD(y)^2-1\bigr),
$$
where $s$ is the smooth transition from zero to one on the unit interval. The square removes the absolute value in the polynomial formula. The support lies in $nD^2\geq 1$, and $c_n$ is eventually one at each regular point.

An invariant smooth function has zero derivative along every adjoint field, by differentiation on the exponential curve of an inner derivation. Thus the product rule gives commutation of multiplication by $c_n$ with the divergence-corrected field derivative on tests. For any test $f$, the integrals of $c_n f v$ converge to that of $f v$ by dominated convergence. This also applies to the differentiated test. Moving $c_n$ inside the derivative allows use of the regular restriction identity and invariance of $T$, proving the claimed vanishing.

This cutoff argument removes the invariance hypothesis on the extension in the uniqueness reduction of `RealAdjointRegularDensity`. The polynomial differential equation there remains a separate hypothesis.
