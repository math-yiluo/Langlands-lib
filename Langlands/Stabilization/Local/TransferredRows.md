# Transferred classes in the finite expansion of X.7.7

`TransferredRows.Statement` relates two expressions used in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2. The first is the endoscopic coefficient of VI.5.4, p. 696, with
the stable coefficients and class fibres of VI.5.1–2, pp. 692–694. The
second is a finite expansion of the type used in X.7.7, pp. 1238–1239,
after (2) and before (3).

## Global classes and their coefficients

For a class $O$ of the selected Levi, `Slot X O` indexes the data in
`GeometricCoefficients.Family` and each individual class in the
corresponding `endoscopicClasses` fibre. A separate singleton accounts
for the maximal datum when the original triplet is quasi-split inner.
The singleton contributes zero in all other cases. The theorem gives
finiteness and the identity of distributions
$$
 A^{\mathcal E}(O)=\sum_a w(O,a)\,r(O,a).
$$
For a datum and lower class, $w$ is `mwCoefficient` on the global data,
and $r$ is the lower stable coefficient after transfer and the specified
lift of stable tests. For the singleton the weight is one, and the row
in the inner case is the stable coefficient itself.

## Local coordinates

`Coordinates` requires a linear map from the mixed almost compact tensor
to the selected Levi's ordinary test quotient. Its value at the insertion
is required to be the given test coordinate $t$. Each term in the finite
list has a global class and a position in its fibre. On **all** pure
tensors the corresponding row applied after the linear map must be the
sum over the terms at that position. A summand has a scalar factor,
`FiniteEpsilon.Family.transfer` on the finite tensor, and an archimedean
linear form on the infinite tensor. This is a factorization hypothesis,
including the finite list and its localization assignments. The theorem
does not prove such a presentation exists or impose a common list for
all test supports.

`Coordinates.Matches` identifies the two coefficients of the finite
expansion. Both include the global weight and local scalar. For the
first one the infinite form acts on the unchanged constant terms. For
the second it acts on the sum of single changes at infinity. At the
mixed insertion each global class therefore contributes exactly the terms
of the finite expansion assigned to it. The support is contained in the
image of the finite list, and the global class sum equals
`FiniteEpsilon.Expansion.sum`. No choice of a single surviving class is
needed for this equality.
