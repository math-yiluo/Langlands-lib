# Proof of the classical reflection decomposition

`Tower.reflection` proves `Tower.ReflectionStatement`. The first two
parts transport the dual quotient action to the two parameter spaces.
The last part computes the constants from the rank-one fields and the
dimension of the mixed representation.

## Isometry groups

In the common algebraic closure, even induction for $E=F$ uses a subgroup
inclusion. `baseSections` sends a matrix $P$ to the section
$x\mapsto X(x)P Y(x)^{-1}$. Evaluation at the identity is its inverse
because every element belongs to this subgroup. The representation law
gives covariance and identifies the action by right translation.

`isometryGrades` first inverts the linear equivalence `Form.gradesEquiv`
from graded coordinates to the dual of the quotient. It then applies
`baseSections` and `squareCoords`. Surjectivity reduces equivariance to
`Form.Standard.dualAction_grades` on a pair of coordinates. On the first,
the action is the one just checked on sections. On the second,
`squareL_act` gives congruence with the required transpose sign. The
residual matrix throughout is the full standard parameter with the
specified determinant.

## Unitary groups

The lift outside the subgroup and the residual section define the
unitary Levi cocycle by `Unitary.ofSection`. On the subgroup its first
and middle coordinates are the given parameters by `first_ofSection`,
`middle_ofSection` and the restriction hypothesis. `unitaryGrades` uses
`Unitary.Cocycle.split_action` to obtain the induced action and the
signed Asai action. `fromQuadraticSplit` substitutes the subgroup
identities and flattens the square matrix in the second coordinate.
`asaiL_act` gives the required intertwining on this coordinate.

## Constants

`reflectionConstants` applies `fields_refine` and `weylLambda_count` to
the full lists. It then uses `induction_constant` and `source_constants`
for `sourceMaximal`. Replacing the pre-induction dimension by $kN_0$
reduces the last equality to `classical_coefficient` with the field
selected by `inducing`.

## Two consequences for the quotient

`SplitsAs.assemble` composes the first coordinate with the section
equivalence `assembled` and the second with the identity. Equivariance
follows componentwise by `assembled_action`, giving a summand for each
twisted residual block with the same pure representation.

`SplitsAs.weilDeligne` evaluates sections on the graph of the geometric
norm and lifts the pure vector into the coordinate space of
`geometricPair`. The Weil action on the first projection follows from
`evaluate_weil`. On the second it follows from the definition of the
pair. The derivative of the first projection along the upper unipotent
subgroup is `evaluate_monodromy`, with the norm weight of induction.
The derivative of each pure coordinate is the sum of the derivatives of
the entries of `rootAction` multiplied by the corresponding vector
entries. These are the geometric pairs before the contragredient used
for Artin factors.
