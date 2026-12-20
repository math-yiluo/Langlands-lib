# Adjoint discriminants in twisted Jordan descent

`jordanDiscriminant` proves [the discriminant comparison](JordanDiscriminant.md)
by applying `jordanDeterminant` to the adjoint actions and the actual
inclusion of dual-number Lie kernels.

The proof equips the field with the norm from the rank-one valuation,
using the value-group isomorphism and residue cardinality as in
`LocalField.residueNormalizedMetric`. This gives the original topology
and precisely `residueNormalizedAbsoluteValue`. The residue characteristic
has norm less than one.

In natural finite Lie coordinates, the rational matrix of the algebraic
adjoint representation acts by conjugation on the Lie kernel. Given a
Lie vector and a linear functional with values in a normed field extension,
the proof evaluates a matrix on that vector, converts the output back to
the Lie kernel, and applies the functional. This test is linear and
continuous by finite dimensionality over the complete ground field.

* On $G$, continuity of the rational-point inclusion and of the rational
  adjoint matrix turns the convergence $u^{p^n}\to 1$ in $D(F)$ into the
  required scalar convergence for powers of $\operatorname{Ad}(i(u))$.
* On $D$, apply the test to the exponential series from `IsLieExponential`
  for the adjoint representation. `Lie.adjointKernelDifferential_mulVec`
  identifies its infinitesimal action with the Lie bracket. Induction on
  powers yields the tested exponential series of $\operatorname{ad} X$.

The closed immersion is injective on the dual-number Lie kernels, and the
induced map intertwines conjugation. Commutation of the two input actions
gives commutation of $\sigma$ with $\operatorname{Ad}(i(u))$ by cancelling
$\sigma$ on the right. The linear comparison now identifies the kernels
and the absolute discriminants. Applying `Real.sqrt` gives the equality
of factors used in the integrals.
