# Pointwise isolation in the first two mixed degrees

The induction order and the packet relations follow
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3, §§1.6 and 1.10, in particular
Hypothesis 1.10.4 and Theorem 1.10.5. The bounds and the reduction at a
single key are consequences of `PureRows`, `MixedIsolation` and
`WholeIsolation`.

## Evaluation at a key

`LocalSystem.PureRange` records the split zero-dimensional endpoint
condition, restricted comparison, earlier packets, the current tempered
relations with multiplicity one and unitarity, and the co-tempered stage
with subgroup indices. Given this range, `PureRange.atKey` constructs
`FirstPacket` in standard degree at most five. The extra hypothesis
`IsolationAt` is required only if the specified parameter is mixed.

* On a co-tempered parameter the scalar conclusion is already available.
* On a tempered parameter outside that range, multiplicity one and regularity
  of the Haar measure turn the distributional identity into the scalar
  assertion by `scalar_iff_alir_of_free`. Regularity is requested only for
  this implication. In either pure range the label is injective.
* On a mixed parameter the paired models place the key in `GlobalCase`.
  `IsolationAt` supplies the identity-parabolic model and a provisional
  packet with assigned isolation and principal and ordered comparisons.
  Only single matching pairs are used. Changing the matching normalization
  preserves the model, unit and extension. The argument of `WholeIsolation`
  now yields the scalar relation and agreement of the characters over each
  label, allowing repetitions.

The endpoint condition converts the row relations to and from subgroup
normalization. `FirstPacket.unitary` takes the earlier global input at this
key alone. On the global range it extracts the unsigned trace using ECR2.
On the tempered range it uses the existing positive forms. A non-tempered
key outside the global range must be co-tempered and fail `DistinctGood`.
Unitarity there is a separate input.

## Application over a p-adic field

`PadicCoPrinciples.pureRange` obtains the range from the comparison
principles, the tempered rows and auxiliary co-tempered calculations through
the bound, and the full induction conclusions in smaller degree. It applies
the binary comparison and the co-tempered calculation before using any
mixed parameter at the current degree. Thus an application in degree five
still requires conclusions through degree four.

Through degree four `firstPacket` supplies the smaller conclusions by
`belowFour`, using `PadicPrior` and, at bound four, compatibility of dual
dimensions. The isolation may depend on the resulting pure range. For the
sum of the two planes on split SO₅, `firstMixedPlane` obtains both forms of
the distributional relations, the scalar relation and constancy on label
fibres. It gives unitarity conditional on the earlier comparison and discrete
realization at this parameter. There is no requirement of a proper induction
chart or an isolation for another mixed parameter of degree four. The
comparison principles and the realizations entering the pure range and the
one isolation are hypotheses throughout.
