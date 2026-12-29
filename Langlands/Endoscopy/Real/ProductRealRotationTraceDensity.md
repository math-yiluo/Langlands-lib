# Absolute convergence and integrated elliptic comparisons

`TraceIntegral ν D z` means that the complex density $D$ is integrable for $\nu$ and that its integral equals $z$. The purpose of including integrability in this predicate is to transport convergence along with the identities.

Assume the support signs give a bijection from oriented classes to rotation signs. Fix a real chart, orthogonal blocks and an ordered presentation as in `alternatingTransform`. For an array $b_X(y)$ indexed by oriented classes, `alternatingTransform_integrable_iff` proves that its entries are integrable exactly when all its alternating transforms in the plane signs are integrable. One implication uses the finite sum. For the converse, every special component is reached by a plane sign vector. Apply `alternatingTransform_inversion` to express any entry as a finite linear combination of the component values divided by $2^m$.

Suppose $V_r(y)$ agrees almost everywhere with the alternating transform of $b_X(y)$ at the component of $r$. Then `traceTransform_density_iff` gives the equivalence

* for every $r$, $V_r$ represents the full sign sum of the packet terms on a test $f$ at dual component $a$,
* for every $X$, $b_X$ represents the individual trace of the reference lift on $f$ at component $a^{-1}$.

Both clauses require absolute convergence. After transporting integrability, the identities follow from `traceTransform_integral_iff` and invariance of integration under almost everywhere equality.

## Specialization to the nonidentity component

In `traceTransform_factored_iff` assume positive $m$ and `Chamber.StableSource`. Let $w$ be a scalar weight on the measure space. Almost everywhere where $w(y)\ne 0$, require a chart realizing the specified orthogonal element with compact torus point $p(y)$ and plane marking $t(y)$, injectivity of its eigenvalue array and `Chamber.FactoredComparison` for $V(y)$. Then the full sign trace sums at $-1$ are represented by $w(y)V_r(y)$ exactly when the individual traces at $-1$ are represented by

$$
w(y)\,\mathrm{twistedValue}(t(y),C.\mathrm{shiftedWeight},p(y),X).
$$

Indeed `StableSource.factoredComparison_iff` expresses the proposed component value as a related sum on any section of the auxiliary signs. The shifted weight vanishes in the distinguished coordinate. By `twistedComparison_twistedValue` the same related sum is the alternating transform of the signed Weyl entries. Multiply by $w$ inside the finite sum, treating zero weight separately, and apply the general density criterion.

This is a reduction for a specified test and weight. It does not establish a twisted character formula for the reference lifts, select their normalization or prescribe an orbital integration measure.
