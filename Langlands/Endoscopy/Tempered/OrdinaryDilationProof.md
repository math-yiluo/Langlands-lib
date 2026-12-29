# Dilation of rational representatives and their weights

`Langlands.Endoscopy.Tempered.ordinaryDilation` proves
`OrdinaryDilationStatement`.

The extension of a rational tangent vector to \(K\) is semilinear and
the geometric adjoint action is \(K\)-linear. A geometric transporter
therefore works for the scaled points as well. Applying the inverse
scalar gives the converse. On the source side the support equivalence
for \(D.\Delta\) and the assumed equality of its values identify the two
image sets under scaling.

`KernelRows.dilateOrbits` multiplies every point in a rational
transversal by the same unit. Rational conjugation is \(F\)-linear.
Coverage follows by applying the old coverage to the inversely scaled
point, and separation by cancelling the unit. `scaled_reps` retains the
finite indexing. `ordinary_index` uses the two transversals to construct
one new ordinary row. `Reindexes` records the point and residual weight
equalities prior to inserting the discriminants.

The stabilizer of each scaled point equals the old stabilizer by the
same linearity and cancellation. `kernelRows` then identifies the quotient
measures using coherence. For the discriminant, multiplying an endomorphism
by a nonzero scalar preserves its kernel. Identify the two quotient spaces
by the identity, conjugate the induced endomorphism and apply the determinant
formula for scalar multiplication. For \(\operatorname{ad}(a^2x)\) this
gives the old determinant times \((a^2)^d\). Taking the square root of
the normalized absolute value gives precisely the Haar modulus to power
\(d\). `term_dilate` combines the measure and weight calculations, and
`rescale_rows` applies them term by term to both ordinary rows.
