# A single restricted comparison with compact unitary tests

This module proves a conditional version of the last scalar calculation of
AGIKMS, arXiv:2410.13504v3, Appendix E.3, pp. 197–199, for a product of two
positive-rank unitary factors. It combines the [ordered angular weights](UnitaryCompactWeights.md),
the [minimal compact type](CompactTypePhase.md), the [absolute entries and
individual characters](MixedUnitaryFactors.md), the [extremal compact
coefficient](CompactExtremalNormalization.md) and [one-test cancellation](UnitaryAuxiliary.md).
The auxiliary profiles may be different at every place. This deduction is
internal to these models.

## What must be computed locally

Fix one auxiliary profile $p$, its ordered embedded weights $m$, and the
local pair $L$ on the available tests. `CompactData p L` has the following
inputs.

* The spectral coefficients $a$ satisfy dominance support and polynomial
  growth. `RegularRestriction` requires their series on smooth periodic
  tests supported away from the walls to give the regular character $\chi$
  with the specified Weyl factors.
* `MinimalEvaluation` identifies $a(m)$ with the value at $1$ of
  $\pi(J^{-1})T f_0$ on a concrete minimal vector in the angular principal
  series. It requires existence of the Jacquet functional, its normalized
  twist $T$ and the vector $f_0$. It is false in degree zero.
* The two blocks have individual character functions satisfying
  `MixedUnitary.Individual`. At every regular point and for every shuffle,
  the entries satisfy `MixedUnitary.Absolute` for some lift. In particular
  the Jacobian and full determinant ratio are part of the input.
* `ChartLimits` recovers $\chi$ and the geometric sum on every regular
  point from the two values of $L$ on a common sequence of available tests.
  This identifies the formulas with the actual pair in the product.

`CompactLaws` lists the independent statements used in the argument. These
are `CompactTypePhaseStatement`, `MixedUnitary.ReductionStatement` and the
three statements `SeriesStatement`, `WallExtensionStatement` and
`PolynomialStatement` in `CompactExtremal`. In particular, the comparison
assumes the spectral phase theorem and the absolute factor calculation.
It does not deduce either from agreement of the two distributions.

## Proof in Lean

All leading principal minors of the identity equal one, giving $f_0(1)=1$.
`MinimalEvaluation.jacquet` evaluates the spectral phase theorem on $f_0$
and then at $1$. The sum of the positive-root differences is
$\sum_i (n-1-2i)m_i$ with indices starting at zero. Thus the spectral phase
is `torusPhase m`, which equals `jacquetProduct m` by `phase_identity`.

Independently `CompactData.formula` sums the geometric entries by
`geometric_eq_closed`. The identity `closed_eq` uses $2r_i=2(n-1-i)$,
so the result is
\[
 (-i)^{\sum_j (n-1-2j)m_j}
 \left(\prod_j z_j\right)^{n-1}\frac{A_m(z)}{A_{2r}(z)},
 \qquad A_v(z)=\det(z_i^{v_j}).
\]
Here and in the spectral phase the imaginary unit is denoted by $i$.
`CompactData.normalized` applies `CompactExtremal.normalize` at the
prescribed separation. This forces every given proportionality multiplier
to equal one and gives a nonzero stable test.

`stable_of_regular` proves nonvanishing even without a proportionality or
a spectral phase hypothesis. If the stable form vanished, its limits would
make the displayed regular expression zero. Compare this formula to the
zero series, whose regular restriction and growth bound are immediate.
`compareCoefficients` and `coefficients` at $m+r$ give zero on one side and
`torusPhase m` on the other, which is impossible. This argument uses the
three analytic statements and the stable limits alone. With a nonzero
stable test $y$, the cross relation now gives the multiplier $T(y)/S(y)$
for twisted and stable forms $T,S$. Applying the normalization result then
gives `CompactData.matching`.

## Global consequence and scope

`SphericalPrescription.compareCompact` takes a single-field prescription
with gap parameter at least `compactBound`, `CompactLaws`, and local
`CompactData` for each prescribed auxiliary profile and its actual pair.
The prescription gives separation by `SphericalPrescription.compact`.
Auxiliary cross relations yield matching tests as above. In addition the
theorem takes a distinguished proportionality, one matching test per
retained finite place, the restricted comparison, normalized pure tests,
factorization, separation and `ProductExtractionStatement`. It applies
`PureTests.singleComparison` to obtain scalar one, equality at all real
places and a nonzero distinguished stable test.

`compareSpherical` takes the retained set to be exactly the exceptional set
of the prescription, which is empty. All finite unit evaluations are still
required in the normalization of the omitted places. These theorems do not
construct a globalization or identify it with a trace formula setting.
The prescription and trace comparison share the auxiliary index and the
forms used in `CompactData`. Identifying fields, places, representations,
measures and transfers for a particular application, and proving the
analytic and trace formula inputs, are separate obligations.
