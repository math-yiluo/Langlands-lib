# The compact quotient trace at a finite level

`quotientLevelFixed` is the closed subspace of the rational quotient
Hilbert space fixed by the finite level \(J\). `quotientLevelTrace`
compresses an operator to that subspace and takes its trace.

For the product test in Kottwitz (1992), §4, equation (4.1), with a
finite Hecke element of level \(J\), the coset function is left
\(J\)-invariant by the defining fixed-vector condition of the Hecke
algebra. The finite scale character is trivial on the compact
subgroup \(J\), so the scale-weighted test has the same invariance.
Changing variables by left Haar invariance puts the image of the
integrated operator in `quotientLevelFixed`.

For a trace-class operator of this form, the compression to the
orthogonal complement vanishes. The trace of the full quotient
operator therefore equals `quotientLevelTrace`.
