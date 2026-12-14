# The Harris discrete-series packet has cardinality $n$

The theorem `harrisDiscreteSeriesPacketCount` proves
`HarrisDiscreteSeriesPacketCountStatement`. Under the rank alternative, any
exhaustive list of the packet members for the dual coefficient, pairwise
inequivalent and indexed by `Fin m`, has $m=n$.

Combine `compactCartanFundamentalSeries` with
`unitaryCoinvariantBound` and `jacquetWeightTranslation` in
`integralBlattnerConstructionReduction` to obtain integral Blattner models.
Apply `semisimpleDiscreteSeriesParametrizationReduction` using these models,
`compactCartanIntegralCover` to make the half sums of positive roots integral,
`blattnerModelDescent` to descend the models,
`strictCoinvariantSquareIntegrability` to establish square integrability,
`blattnerCartanTrace` to compute the trace on the compact Cartan,
and `compactCartanFormulaOrbit` to distinguish compact Weyl orbits.
The theorem `discreteCoefficientCuspidality` makes the inverse coefficients of
$K$-finite vectors available as cusp forms. Apply `cuspidalRegularMomentReduction`
to `cuspidalIdentityLimit` to detect a regular moment. Use
`discreteEllipticOrthogonality` for the elliptic pairing and `discreteSeriesRegularCharacter`
to obtain regular characters on the norm-one group.

For each positive rank $r$, apply `discreteSeriesParametrizationReduction`
to the unitary group of signature $(r-1,1)$. The theorem `compactCentreDerivedProduct` gives the
central product decomposition of the zero group, and `compactCartanExponential`
applies to both the zero group and the derived group. The resulting parametrization gives the
one-place classification by `harrisOnePlaceFromParametrization`. At the
distinguished place the classes correspond to Weyl cosets, with index
$n!/(n-1)!=n$. The compact places contribute no further choices.
`harrisOnePlacePacketCountReduction` transfers this count to the given list.
