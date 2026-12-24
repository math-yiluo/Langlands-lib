# Determinant covariance on residual generators and good reflections

This is a conditional step toward the even orthogonal restriction in AGIKMS,
Remark D.2.2, p. 182. The unpaired integral and its normalization are in
§1.7, pp. 24–25. Section 1.10, pp. 29–30 gives the generators and their
component projection. Page 30 specifies the Levi extension, its twisted
trace normalization and its composition with the normalized operator.
The determinant and packet conventions are in §§1.5–1.6, pp. 20–23.

Fix a nonempty block presentation \(q\) at a presented tempered parameter \(x\).
Write \(y\) for its residual parameter. Assume that \(y\) is presented, has
even orthogonal kind and has a multiplicity-free packet. The endoscopic
relation `ECR2` is assumed for tempered parameters of the residual group when
it is strictly smaller. Assume the component determinant vanishes on the
central vector at \(x\), so that it defines a character \(\delta_x\) of the
full component quotient. Let \(\chi\) read \(+1\) on the ambient identity
component and \(-1\) outside it. Its restriction to the parabolic must read
the corresponding sign on the residual projection. In both endpoint cases
`F : R.LeviFactors q` requires second countability of each general linear
block group and of the residual group of points.

## Residual packet and Levi comparisons

At the split zero endpoint assume `B.TrivialEndpoint`. For every group
indexed by split \(O(0)\), its group of points must be a subsingleton.
This imposes no packet cardinality condition.

Away from this endpoint assume `ResidualComponent B y 0 1`. At the given
even orthogonal kind this requires linear independence of the full
characters, splitting tests by component, and a determinant twist with a
permutation of **residual** packet occurrences. The permutation twists the
labels and multiplies their pairing at every occurrence vector \(s\) by
\((-1)^{\det_y(s)}\). The hypothesis also supplies a component character
and an involution outside the identity component. In `ResidualComponent B y s ε`
the representative \(\varepsilon\) is the identity on plus vectors and the
outside involution otherwise. The packet action here is an input at \(y\).
The induced covariance below concerns \(x\).

In this same branch `GeneratorMatching` requires a representative
\(\varepsilon\) satisfying `ResidualComponent B y s ε` together with
`CoTempered.LeviProduct.Matching F w s ε Y` for each of the following pairs
\((w,s)\).

* Use \((1,e_k)\) at every residual index \(k\).
* Use \((w_j,0)\) at every good reflection \(j\).

The matching includes a joint test relation and a paired Levi trace
normalization on matched tests. This trace equals a stable linear factor
times the sum of the residual endoscopic values. A fixed general linear
trace comparison must have nonzero common value. For supported residual
tests one needs a matched sum with the tensor relation when its length
differs from one, giving a joint match on product tests. Tests on the
complementary component must give a joint match with zero.

## Lifts and normalized operators

* For every Weyl element the lift acts on the Levi by the prescribed signed
  conjugation for the linear twists. Their block automorphisms square to
  the identity.
* The normalized operator at the identity acts pointwise as the identity.
  For each good reflection `ReflectionIntegral` gives one Weyl kernel shared
  by all residual classes, with the integrating subgroup in \(\ker\chi\).
  It requires the normalized operators to have the scalar analytic
  realizations specified in `WeylKernel.Realizes`.
* `ReflectionChart` identifies the full group and its identity component
  with the full and special orthogonal groups in one even frame. For each
  good block, multiplication on the left by a connected element brings
  either the representative or its inverse to a signed matrix reflecting
  just that block of the stated width.

`DeterminantCovarianceStatement` concludes that for each residual class \(c\)
there are a residual class \(d\) and an equivalence
\(E:\chi\otimes I(c)\simeq I(d)\) such that for every residual generator and
every good reflection \(n\),
\[
 T_d(n) E f=\delta_x(\operatorname{component}(n))\, E(T_c(n)f),
\]
where \(T\) is `pairedOp`. The same \(E\) works for all these generators.
The conclusion is `InducedLabels.DeterminantTransport`. It makes no
assumption about a marking of the induced constituents.
