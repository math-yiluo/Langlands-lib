# Local constancy of the cutoff in the ambient dual

Fix a source chamber containing an angle in `unitaryLiePositiveAngles` and a
smooth compactly supported scalar cutoff. The theorem
`eventuallyEq_unitaryLieChamberCutoffTransform_negativeTrace` shows that the
cutoff transform is locally constant in the ambient real dual at the negative
trace covector of an imaginary diagonal \(D\) with distinct angles in each
factor and covector in `unitaryLiePositiveDualCone`.

The proof uses the support of the collision distribution on the positive
semidefinite cone. The theorem
`unitaryLieChamberCutoffTransform_eq_of_eqOn` identifies the transforms of two
positive covectors agreeing on this cone by evaluating both with the same test.
The covectors vanishing on the cone form the submodule
`unitaryLiePositiveConeAnnihilator`.

Write \(N\) for the map sending a matrix to its negative trace covector and
\(A(a)\) for the imaginary diagonal associated to an angle increment \(a\).
In finite-dimensional real coordinates, the proof uses the parameter map
\[
  (a,B,r)\longmapsto N\!\left(e^{-B}(D+A(a))e^B\right)+r,
\]
where \(B\) is signature-skew and \(r\) belongs to the annihilator. Its strict
derivative at zero is \(N(A(a)+DB-BD)+r\). For any covector \(q\), the trace
gradient \(X\) satisfies \(N(X)=q\) on the cone. The regular diagonal
commutator decomposition writes \(X=A(a)+DB-BD\), so the choice
\(r=q-N(X)\) proves surjectivity. The strict derivative theorem then maps
the neighborhood filter of zero onto that of \(N(D)\).

On the parameter neighborhood, the cutoff is invariant under the addition of
\(r\) by cone support and under the conjugation by \(e^B\) by Haar invariance.
The remaining angular cutoff is locally constant by
`eventuallyEq_unitaryLieCartanCutoffTrace`. Transport through the parameter map
gives the ambient dual equality.
