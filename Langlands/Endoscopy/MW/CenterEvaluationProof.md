# The fixed center in simple root coordinates

`Langlands.Endoscopy.MW.centerEvaluation` proves
`CenterEvaluationStatement`. The logarithm construction adapts the
integral extension and averaging argument of
`Langlands.Endoscopy.Weighted.LeviCenterProductProof` to prescribed
values, whether or not a torus point realizing them has been given.

The simple coroots are linearly independent over \(\mathbb Z\), so
the linear combination map from the free module on the simple indices
into \(Y\) is injective. Map its generators to the principal logarithms
of the prescribed numbers. By divisibility of \(\mathbb C\), Baer's
criterion extends this additive assignment to \(Y\). Average the
extension over \(\Gamma\). Each summand has the same values on simple
coroots because the principal logarithms are constant on their orbits.
Exponentiation gives the required invariant character. Its values are
one on the simple coroots in \(J\).

For the evaluation formula, the hypothesis that \(z/\gamma(z)\) kills
all coroots implies that the values of \(z\) on coroots are constant on
orbits. This applies in particular to a fixed character. Thus the
choice of orbit representatives in `StandardLevi.eval` is immaterial.
Extend an assignment on the omitted orbits by one elsewhere and use
the lift just proved to obtain surjectivity.

A character in the kernel kills the omitted simple coroots as well as
those in \(J\). Every coroot belongs to the integral span of the simple
ones, so this character is in the fixed ambient center. The converse
follows by evaluation.

Finally, if \(z\in Z_M\) has coboundary in \(Z_G\), lift its invariant
simple values to \(u\in Z_M^\Gamma\). Then \(z/u\) kills the simple
coroots and hence belongs to \(Z_G\). Conversely \(z\) and \(z/u\)
have the same coboundary, which lies in \(Z_G\) by stability of that
subgroup under the based action.
