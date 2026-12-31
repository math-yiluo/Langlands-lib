# Lie stability of finite Jacquet expansions

`jacquetExpansionStability` proves `JacquetExpansionStability`. This is the
closure property needed to apply moment generation to weighted integrals.

Write $g=n^{-1}w_0$ for the section argument. For a fixed Lie algebra vector
$X$, first differentiate the section translated by $g^{-1}$ and evaluate at 1.
The resulting `tangentCell` is integrable on a sufficiently deep cone.
Indeed, translation replaces $X$ by $\operatorname{Ad}(g)X$ in the derivative
at $g$. Its coordinates in the trace basis are adjoint polynomial weights.
`jacquetWordBounds` applies to each product of one such coordinate with the
original weight. Finiteness of the basis gives a common depth for the estimates.

The integral of this tangent density, multiplied by the original entire
coefficient, belongs to the expansion space. Additivity in $X$ follows on a
common deep cone by integrability. Agreement there suffices for membership,
since a family vanishing there is a generator with zero coefficient. The
restricted root spaces span the Lie algebra. The sign at the regular element
separates the two nilradicals from the Levi, and the Levi splits into the
split and zero Levi directions. The four cases are as follows.

* In a split direction $H$ the coefficient gains the entire factor $y(H)+\rho(H)$.
* In a zero Levi direction the evaluation identity `JacquetWord.append_eval`
  appends a letter to the differential word. Extend the new functional
  algebraically from smooth vectors.
* A nilradical direction gives zero by induction covariance.
* In the opposite nilradical `jacquetRadicalTransfer` changes the weight.
  The estimates above and the word bounds give all three integrability
  hypotheses on one cone.

Finally the derivative of the original section at $g$ in direction $Z$ uses
$X=\operatorname{Ad}(g^{-1})Z$ at the identity. Invariance of the regular
trace form puts each inverse adjoint coordinate in the same coefficient
algebra. Insert these coordinates into the weights, integrate the finite
sum on a common cone, and extend the resulting membership from generators
to their span by linearity in the family.
