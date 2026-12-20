# Compact orthogonality for the scalar spin trace

Write $\tau$ for `realSpinTrace m`. The number $D$ of even subsets of
$\{0,\ldots,m-1\}$ is `realSpinDegree m`. It is positive since the empty set is
even. For a right invariant Borel probability measure on `RealCliffordSpin m`,
`integral_realSpinTrace_mul` gives

$$ D \int \tau(xs)\tau(s^{-1}y)\,d\nu(s) = \tau(xy). $$

This follows from the even basis pairing in `KPTraceSpinBasis`. Translate the
integral on the right by each lifted monomial $b_S$ and sum. The translated
integrands are continuous on a compact group, so we may sum inside the integral.
The pairing with arguments $xs,s^{-1}y$ then evaluates the sum at every $s$.
Taking $x=y=1$ and using inversion symmetry gives `integral_realSpinTrace_sq`.

For a complex spin coefficient $H$ in the sense of `KPTraceSpinType`,
`IsSpinCoefficient.reproduce` gives

$$ D \int \tau(xs)\,H(s^{-1})\,d\nu(s) = H(x). $$

Expand $H(s^{-1})$ in the even basis, apply the first formula at $y=b_S$ to
each term, and recognize the expansion at $x$. This yields a compact averaging
formula without decomposing the spin action into irreducibles.
