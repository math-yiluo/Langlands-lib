# One-pair calculations for the remaining proper parameters

The [degree argument](WordDegree.md) calls `ParabolicAt` on non-tempered parameters outside the distinct-good locus which are either co-tempered or have no positive presentation by self-dual blocks. The following criteria for this input are derived from the local induction in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.6 and 1.10.

## A chosen pair

`SinglePair` permits one of two calculations on precisely one general linear factor.

* A self-dual factor with the chosen intertwining operators requires normalization of its parabolic model. The [origin induction](OriginInduction.md) criterion takes this presentation directly.
* An `UnmarkedPair` has a non-self-dual factor. The embedding of residual good places is bijective and padding carries the residual Arthur representative to the actual Arthur representative of the target. Here one may supply `OriginFormula` or the ordinary induction trace statement and a [spanning model](SpanningInduction.md). The former compares the matrix of induction using tests at the residual Arthur representative. The latter uses a span of linked pairs and does not assume finite length of the induced representations.

`ParabolicAt.of_single` uses this choice together with the general linear strings. The hypotheses concern only the parameter under consideration.

## Choosing from a catalogue

`ParabolicAt.of_catalog` uses `InductionCatalog.consequences` to obtain the strings and pair removal. The tensor catalogue and packet coordinates give injectivity of conjugate duality by [the double dual trace calculation](WordPairs.md).

If a self-dual block occurs twice, `PairRemoval.single` makes a positive presentation with just this one factor. The domain of `ParabolicAt` then forces co-temperedness. Thus the normalization hypothesis for length-one presentations is needed only there. Otherwise `PairRemoval.unmarked` takes a proper presentation of length one, which exists by non-temperedness and failure of the distinct-good condition. The absence of repeated self-dual blocks gives all the extra properties of `UnmarkedPair`. This is the only case in which the second comparison is requested.

`ParabolicAt.of_charts` is a separate direct application for the fuller `OnePairCharts` hypotheses. It uses `OnePairCharts.spanning` and the ordinary induction trace statement. These reductions leave the catalogue and the analytic input in the chosen alternative as hypotheses.
