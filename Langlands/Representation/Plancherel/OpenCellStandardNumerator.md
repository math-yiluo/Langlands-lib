# Standard compact numerators from open-cell support

Consider two closed parabolics with a common Levi \(M\), closed unimodular
radicals \(U,U'\), continuous Levi projections, and a common compact open
subgroup \(K\) giving the two compact pictures. The integral uses compatible
Haar and quotient measures and the squared modulus compatibility of the
standard operator. Work on a set of unramified characters where the
standard integral has full source domain.

`OpenCellStandardNumeratorStatement` assumes \(P\backslash G\) is compact
and \((U\cap U')\backslash U'\) is Hausdorff with measure finite on compact
sets. The latter quotient maps homeomorphically to the chart in
\(P\backslash G\) by sending a left coset to the left \(P\)-coset of any
representative. Suppose a polynomial \(p\) in the normalized Jacquet action
of a Levi element \(z\) sends each universal class to a class represented by
a section supported in that chart. Suppose also that \(z\) acts on the
twisted target inducing representation by the value of a regular function
\(a_0\). Then \(p(a_0)\) times the standard compact operator is polynomial on
the full-convergence set.

The proof lifts a fixed compact input to the universal induction. The
supported representative of its transformed class has common compact
support in the quotient chart. Local constancy descends from \(U'\) to the
left quotient, and specialization evaluates each sample of the integrand
as a polynomial family. The finite compact integral therefore gives a
polynomial identity value. The comparison of full-parabolic and Levi
normalization preserves the specialized function, so the weak integral
relation identifies this value with that of the standard operator.

At the identity, the standard operator vanishes on the radical relation
span by right intertwining and target covariance. With the inverse
half-modulus in the normalized Jacquet action, covariance also takes the
action of \(z\) to its action on the target inducing representation.
Semilinear polynomial evaluation therefore identifies the integral of the
supported representative with \(p(a_0)\) times the identity value on the
fixed input.

Finally, `isPolynomialOperatorOn_standardCompactOperator_of_identity` uses
right intertwining to express each compact evaluation as the identity value
of a translated input. The open stabilizer of the original input fixes each
output. Polynomial evaluation on its finitely many right cosets then gives
a polynomial family in the fixed compact picture.
