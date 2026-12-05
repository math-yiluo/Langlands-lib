# The action on the weighted polynomial closure

`BallLeviAction.IsRegular` requires an expression for the action on the
complex Levi subgroup as a finite sum of fixed operators multiplied by
polynomials in the entries of the matrix and its inverse.

The construction also requires a compatible `BallSectionWeight` given by
\(W(z)=T(J(s_z,z))\), where \(s_z\) is the reflection section and \(J\)
denotes the block-diagonal factor `ballLeviFactor`. The weight must satisfy a
finite uniform upper bound for
\[
(1-\|z\|^2)^{-(r+1)}\,\|W(z)\|^2
\]
on the open ball, with the operator norm on \(W(z)\) and the Euclidean
norm on \(z\). `BallLeviAction.sectionWeight` constructs this weight
under the bound, which ensures continuity of `ballWeightedToLp` from
the uniform norm to the invariant \(L^2\) norm.

For a form-preserving matrix \(a\), write \(y=a^{-1}\cdot z\). The action
in polynomial coordinates sends \(p(z)v\) to \(T(J(a,y))p(y)v\). Each
entry of \(J(a,y)\) belongs to the scalar uniform polynomial closure by
substitution. Since \(J(a,y)^{-1}=J(a^{-1},z)\), the inverse entries
belong to it as well. Evaluating the regular expression for \(T\) then
gives a finite sum of fixed vectors multiplied by functions in the scalar
closure. Multiplication of a scalar function by a fixed vector is continuous
in the uniform norm, so each summand maps into the weighted polynomial
space under `ballWeightedToLp`.

The reflection identity in `HarrisBallLeviAction` identifies the weighted transformed vector with the
induced action almost everywhere. Linearity gives invariance on the weighted
polynomial span, and continuity extends it to the \(L^2\) closure.
`ballPolynomialAction` is the restriction to that closed subspace. It
preserves the norm and is jointly continuous for a continuous matrix action
of a first-countable group with continuous inversion.
