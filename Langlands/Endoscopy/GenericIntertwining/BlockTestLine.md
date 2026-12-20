# Compact tests on a line of block operators

This is a conditional form of the reduction in AGIKMS v3, §§1.8 and
2.1–2.3, for nonarchimedean general linear groups. It connects the
calculation of the maximal coefficients on test sections with the
normalization and limit in `BlockApplication`.

For an operator family $X$, a direction $d$ and line data $x$, the
`segment` at $t$ uses the block tensor with parameters $d_i t$, the
unnormalized operator of $X$ on that tensor and the functionals
$x.Ω(t)$ and $x.Ωw(t)$. The predicate `Tests` requires `TestProduct`
for this segment with the given self-dual additive measure. Each adjacent
exchange uses the entry of `coefficient` formed from the tables $X.L$,
$X.D$, $X.e$ in the original block labels. The product tree includes
the intermediate functionals and the Weyl integral identities. Its
leaves include a nonzero inner test, the two test evaluations, source
uniqueness and the inner coefficient calculation.

`evaluations_of_tests` assumes these data on a punctured neighborhood
of a point in the continuation domain. At each parameter,
`TestProduct.coefficient` gives the equation with scalar
$\prod_{a\in\operatorname{Inv}(w)}C_a(t)$. The lemma
`Lift.LineEvaluations.of_products` identifies this with the list product
for any enumeration without repetitions. The existing source continuation,
meromorphic evaluations and continuity at zero in `Line` supply the other
fields of `Evaluations`.

`stable_of_tests` and `twisted_of_tests` use the inversion set's own list,
positivity and irreducible tempered blocks. The limit and cancellation
from `BlockApplication` then give
$$
  x.Ωw(0)\bigl(R(0) f\bigr) = x.Ω(0)(f)
$$
for all source sections, with the operator expressed by `atParameter`.
The first result assumes ordinary block matching. The second assumes
matching with the reversed, pinned pullbacks and uses `pinnedPairTransport`.
Neither result constructs the line data or establishes the leaf tests.
The identity permutation is handled separately by `BlockLine.Operators.one`.
