# The rational algebra action on the descended Harris CM abelian scheme

The input is a family of étale maps `g i : W i ⟶ S` of connected admissible
CM bases whose images cover `S`, classes on the charts forming a matching
family in the connected unpointed Harris CM presheaf at the given level, with
compact Tate-normalized representatives, and a polarized descent model `R`
of the datum `coverDatum` of that family. The datum is formed using connected
geometric-point Hom faithfulness and geometric coarse rigidity at the level.
A polarized model of a different Čech datum does not supply the chart
compatibility used here. Connected étale rational Hom descent,
`ConnectedEtaleRationalHomDescentStatement`, is a further explicit premise.

`PolarizedCoverDescent.descendAction` produces a rational algebra action of
`A` on the global abelian scheme of `R`. Its restriction along each original
chart map equals the action of that chart's representative conjugated by the
rationalized chart comparison, namely `PolarizedCoverDescent.actionAtChart`.

The transported chart actions satisfy the matching equations on connected
locally Noetherian tests by `PolarizedCoverDescent.actionAtChart_compatible`.
Rational Hom descent then descends the endomorphism of each algebra element.
A geometric point of one covering chart detects equality of rational
homomorphisms over the connected base, by geometric-point Hom faithfulness.
This gives injectivity of restriction to that chart, from which the algebra
laws of the descended map follow. The construction first proves existence of
the action with its chart equations and then chooses one.
