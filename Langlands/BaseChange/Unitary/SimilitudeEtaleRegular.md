# Matrix regularity in a chart over an étale center

For an $F$-algebra chart $q:B\simeq M_n(A)$ over an étale commutative
$F$-algebra $A$, `similitudeEtaleMatrixChart` identifies $K\otimes_F B$
with a product of matrix rings over an algebraically closed extension
$K/F$, indexed by $F$-algebra maps $A\to K$. Its value on $1\otimes x$
at an index $a$ is obtained by applying $a$ entrywise to $q(x)$. This
combines `KottwitzLocal.tensorMatrixEquiv` with
`EtaleExtensionSplit.evaluationEquiv`.

`similitude_separable_of_etale_chart` assumes that after each such extension
no nonzero square-zero element commutes with $1\otimes x$. It deduces
separability of the characteristic polynomial in every specialization
$A\to L$ to a field. Take $K$ to be an algebraic closure of $L$, with the
induced $F$-algebra structure. Any square-zero matrix commuting with the
selected factor extends by zero to the full product. Transport back by the
chart and use the assumption to see that this matrix vanishes. Apply
`similitude_charpoly_separable_of_no_square_zero` and descend separability
along $L\to K$.
