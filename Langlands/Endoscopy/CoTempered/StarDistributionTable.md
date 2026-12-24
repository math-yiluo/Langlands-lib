# Ordinary Jacquet transfer on component tests

`StarDistributionTableStatement` specializes the distributional reduction to the local packet table in the bounded tempered range. It is an internal criterion for the ordinary diagram and induction in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix C, pp. 170–174](https://arxiv.org/abs/2410.13504v3).

The tests run over all groups of the table. At a full even orthogonal group, a `Piece` is supported on one component. Elsewhere the test is unrestricted. For an ordered split the negative factor enters the first variable of the bilinear pairing. The factors are twisted calculations from `StarTableDiagrams.Factor` with the actual starting and finishing keys, and the two copy counts are specified separately.

* `Split` requires a common finite descent identity on finite families of irreducibles and tensor pairs for the actual Jacquet maps restricted to the stable spaces.
* `Matched` requires, on each supported test at a packet endpoint, a finite expansion in supported tests matching individual tensors. The coefficients expand every irreducible character on the given test. The pairing there must be the same combination of normalized products of connected evaluations, multiplied by the component index. This is required at both packet endpoints.
* `Concentration` requires the starting pairing to vanish off its rank and on the opposite component at a full even orthogonal group.

`Closed` requires the cuspidal induction partner and these splits for each order above one and each vector with one negative selected copy, with the determinant preserved. `Row` uses a single closed set and requires the outer splits for every vector and its projection after shortening.

Assume the distributional factor and descent criteria, the derivative bound and split criterion, local independence and the Jacquet twist criterion. The local inputs are component temperedness, pairing bijections, regular Haar measure and determinant action in the indicated range, the sign conditions and actual Jacquet operators. For a present block of length at least two with source degree within the bound, take a shortening in the same family. `Row` then yields a single recursive set of scalar data with Jacquet diagrams for every vector of the row. The matching expansions, finite descent, twisted calculations and cuspidal partners remain inputs.
