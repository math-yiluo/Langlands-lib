# Real parity of the change furnishing the away frame

`VirtualReference.CMRealComparison` pairs an away frame at a change $b$
with the equivalence between the real norm test at $b$ and `VirtualForms.RealParity`
for a CM type. For even $[E:\mathbf Q]n$, `exists_cmRealComparison`
constructs such a change for the given reference, CM lift, isogeny, trace
basis and translating unit with nonzero diagonal functional. It also retains
the factor $c$ in the polarization identity on the geometric special fibre,
expressed as a virtual change.

The period comparison `exists_cmPeriodData` gives an away change $b$, a
field element $c$, and both the row and polarization identities. Applying
`exists_realParity_change` to the row gives the real parity equivalence for
$d$ of value $cb$. Its quotient by $b$ represents $c$ in the fixed field.

To remove this factor from the real norm test, the proof first identifies
the restricted involution with complex conjugation by
`virtualReferenceConjugation`. The fixed field lies in the maximal real
subfield, and its action on the special fibre is self-adjoint for the
averaged polarization by `cmAverage_adjoint`. The polarization identity
and `positive_of_polarization_factor` give positivity at every real embedding
of the fixed field. Here positive dimension follows from the CM type degree,
and the averaged polarization is rational by `cmAverage_isRationalPolarization`.
Multiplying the signs shows that the rational norm is positive, hence a
real norm from the imaginary quadratic field. The quotient criterion
`evenAt_iff_of_ratio` now transports the equivalence from $d$ to $b$.
