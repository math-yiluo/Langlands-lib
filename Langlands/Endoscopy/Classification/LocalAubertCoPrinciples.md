# Assembling the p-adic co-tempered row principles

This is an internal reduction of the inputs to [PadicCoRows](PadicCoRows.md)
and [LocalAubertPadicMatching](LocalAubertPadicMatching.md). The application
is to the simultaneous induction for Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3, Hypothesis 1.10.4 and Theorem 1.10.5, pp. 32–33,
and the co-tempered character calculation in Theorem 5.4.1, pp. 102–103.

`padicCoPrinciples_iff` identifies the two remaining general principles for
an arbitrary word predicate. Projection gives word support and principal
reduction. In the reverse direction the proof uses the following calculations.

* `binaryRows` supplies the binary isolation comparison.
* `singlePair`, `centralExchange`, `componentInduction`, `generalStep` and
  `packetReturn` combine with word support for the early row principles.
* `componentOrderedFibers`, `orderedImage`, `orderedLifting`,
  `orderedTemperedMatching` and `determinantCovariance` supply the generator
  principles.
* `orderedAubert` supplies the ordered reduction. Principal reduction is the
  remaining transfer input.

`PadicCoPrinciples.of_support` takes the two inputs directly. For the common
and signed Whittaker rows, `of_common` and `of_signed` apply
`commonSupportedWord` and `signedSupportedWord` to the restricted comparison,
residual pairing, multiplicity freedom and smaller tempered ECR2 in the
word support condition. This leaves principal reduction as the only argument
to the construction of the principles for these predicates.

`PadicOrbitalStage` groups the two induction hypotheses, the component
supplement, the normalized character output, the co-tempered scalar stage,
its bridge inputs and relations, and the point version of the stage.
`PadicOrbitalRows.stage` applies `PadicCoPrinciples.orbital` with the
assembled principles. It still requires the local rows through the target
degree, the lower induction conclusions and the geometric, matching and
scalar data in `PadicOrbitalRows`. The construction of the principles does
not assert existence of those rows or data.
