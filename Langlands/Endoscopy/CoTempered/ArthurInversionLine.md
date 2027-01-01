# Regular line comparison from inverted roots and weights

`ArthurInversionLineStatement` is an internal criterion for comparing the
Arthur normalizations in the regular operator model of the AGIKMS §6.2
reduction. It keeps the two inversion sets separate.

An `ArthurInversions` record over a common field and extension has a
geometric Frobenius lift, a finite family of continuous Weil–Deligne pairs
with complex shifts, and a finite family of nonzero local constants.
`Realizes` uses a reciprocity family, a conditional epsilon system with
its law, an additive character and a self-dual measure. It requires the
following formulas for a section $C$ and lift scalar $c$.

* For $z$ in the convergence region and $s=0,1$, the value $L_C(z,s)$ is
  the product of the spectral values at regular points $s+z\delta_i$.
* The epsilon function is the product of the full conditional epsilon
  values at the same shifted arguments for every $z,s$.
* The lift scalar is $c=(\prod_j\lambda_j)^{-1}\epsilon_C(0,1/2)$.

For an `ArthurOperatorData` entry and a chosen element, the first part
extracts such a realization with `ArthurLifts.inversions`. Its weights
and labels are exactly those reversed by the signed action. The shifts
come from a single additive map on weights.

For two realizations with the same reciprocity and epsilon data,
`Aligned` requires a bijection preserving shifts and identifying the
Weil–Deligne pairs up to equivalence, and a second bijection preserving
the individual local constants. The Frobenius lifts may differ. The
conclusions are equality of lift scalars and equality of the reciprocal
normalizers on the common convergence region. With nonempty overlap, a
continuous homomorphism carrying the smaller radical into the larger,
the parabolic correction of the representatives and `CommonMeasure`,
the assertion gives a map on the Weyl domains satisfying the representative
formula and `MatchesWeyl`. The alignment and the common measured coordinates
are geometric inputs.
