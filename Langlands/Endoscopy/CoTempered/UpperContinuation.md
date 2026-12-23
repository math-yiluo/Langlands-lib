# Continuing a compact intertwiner in mixed parameters

The two paths of AGIKMS, Theorem 6.5.1, Steps 1 and 2 use arrows between
induced representations at variable exponents. This module gives an internal
construction used to pass from rational compact operators to the equivariant
maps required in `UpperSeries`.

For series $A,B$ on a common mixed parameter space, `Series.Initial` takes
entire twists and unimodularity of both radicals. The initial compact operators
are indexed by a set $\Omega$ of source characters. They have rational
continuation data with polynomial numerator $N$ and regular denominator $d$
nonzero on $\Omega$. Near one parameter, the source characters lie in
$\Omega$ and the operators intertwine the actions in the two compact pictures.
`Initial.ofInduced` obtains this last condition from actual intertwiners there.

`Initial.commutes` proves that $N(\chi_A(p))$ intertwines for every $p$.
The compact actions are polynomial in the respective unramified characters.
For a fixed vector, expand the first operator in each composite as a finite
sum with regular coefficients. Pairing the second operator against any
algebraic linear functional now gives an entire scalar function of $p$, even
when the two character maps differ. The initial equality, multiplied by $d$,
extends by the identity principle on the whole mixed parameter space.
Algebraic duals separate points.

`Initial.arrow` transports $d^{-1}N$ to the induced representations.
`Initial.rational` supplies its rational presentation, and `arrow_agrees`
and `arrow_eq` identify it with the initial operator in compact and induced
coordinates, respectively. Division by zero gives the zero map at a zero of
$d$. This convention makes no assertion of regularity at that parameter.
`Initial.regularRatio` scales the initial family by $a/b$ for regular $a,b$
with $b$ nonzero on $\Omega$. Its numerator is $aN$ and denominator $db$.
`regularRatio_apply` verifies the scalar formula on induced vectors, including
the zero convention. Existence of the rational data and regularity at a
specified point require separate inputs.
