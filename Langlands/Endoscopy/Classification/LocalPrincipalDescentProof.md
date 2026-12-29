# Proof of matching of principal constant terms

`Descent.Extends.value` applies
[`parabolicOrbit`](../SimultaneousTransfer/ParabolicOrbit.md) to the
trivial character. Its kernel contains the radical. The ambient orbit
supplies integrability, `Descent` supplies the Iwasawa formula and
`Extends` gives the centralizer isomorphism, measure comparison,
Jacobian and discriminant identity. Rewriting the chart constant term
by `Descent.formula` identifies the normalized Levi integral of the
constant term with the normalized ambient integral of the test.

For fixed ambient tests, `Row.Lifts.matches` forms a linear functional
on pairs of orbit sums by evaluating the target sum and subtracting
the evaluation of the source sum. Each matching equation puts the
corresponding weight pair in its kernel. The kernel therefore contains
the span of these pairs and in particular the lifted Levi pair.
Evaluation of this pair expands into sums over the two finite sets of
the Levi row. Replacing each ambient evaluation by the corresponding
Levi evaluation proves the required equality.

`principalDescent` applies this argument to each of the rows supplied
by `RowDescent`, using the restriction of the classical test to the
identity subgroup.
