# The normalized comparison on variable squares

`LateSquareComparisonStatement` gives a criterion for the product
comparison in `LateChartInput`. It is an internal reduction for the
globalizations of Arthur, *The Endoscopic Classification of
Representations*, Lemma 7.3.2 and (7.4.7)–(7.4.16), and Mok,
*Endoscopic classification of representations of quasi-split unitary
groups*, arXiv:1206.0882v5, §§8.3–8.4, especially (8.4.1)–(8.4.10).

Assume `OrbitalMatches`, `PointECR1` and `PointECR2` at the
distinguished and auxiliary keys. For each global component $z$ and
variable place $v$, localize $z$ to $y_v$ and add the class of the
local Arthur element. The distribution `jointDistribution` at this
place is

$$
[G_v:G_v^0]^{-1}\sum_j
\langle y_v+[s_{\psi_v}],j\rangle\,\Theta_j .
$$

The sum counts packet occurrences, using the actual subgroup index.
`variableProduct` multiplies these distributions evaluated on the
tuple, with `none` for the distinguished place. The first assertion of
`LateSquareProductsStatement` identifies this vector as the unique
`TransferProduct` at scale one. This is equality of the values, with
no claim of uniqueness for the matching functions.

At positive degree, fix an admissible outside space, an outside test
and a vector $w$ of outside values. Let $V$ be a submodule of the
product of the ambient Hecke space and the space of component vectors.
Suppose for each tuple of variable squares some normalized transfer
product $Y$ gives a pair in $V$ consisting of the corresponding adelic
test and `withOutside w Y`. Then the pair formed with `variableProduct`
belongs to $V$ for **all** variable test tuples. The outside factor at
$z$ is evaluated at the global Arthur translate of $z$.

`LateSquareGeneratorsStatement` applies this with the simultaneous
`cutSpan` of `LateCutComparison`. For a pure complementary test built
from the extra finite places and a remaining square, `NormalizedSquares`
requires a single $w$ across variable squares. Its origin must be the
product of the extra local values times the scaled sum of the remaining
operator traces, as in `AllGenerators`. The normalized transfer product
can be chosen separately for each square tuple and complementary test.
The conclusion is equivalence with `AllGenerators`, including its single
family of transfer values independent of the complementary test.

The orbital assumptions cover all allowed representatives at the
variable places. The criterion requires scale one throughout and does
not establish the underlying global comparison in `cutSpan`.
