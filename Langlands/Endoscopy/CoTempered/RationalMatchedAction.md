# Component actions in matched charts

Suppose `P` is an `OppositeChart` with Levi $M$ containing the outside
involution $\varepsilon$. Let the ambient and Levi terminal families match
their respective rational charts. The construction `OppositeChart.matchedAction`
supplies a face action for each lift of the longest representative. This
is an internal step toward comparing the component action of AGIKMS,
Appendix B, §§B.4–B.5 with opposite induction in Theorem B.2.3(5).

`Matches.chartAction` uses the same root permutation as the given terminal
family. It transports the group automorphism through the chart using the
three subgroup tests of `Matches`. In particular `chartAction_apply` identifies
its action in the original group with conjugation by $\varepsilon$.

For either parabolic, $\varepsilon$ lies in the parabolic and normalizes its
radical by the semidirect decomposition. Since $\varepsilon^2=1$, conjugation
preserves membership in each subgroup in both directions. On the rational
Levi the group charts agree after taking underlying group elements. Hence
conjugation commutes with the Levi chart. This gives `matchedStandard` for
the standard parabolic. For its opposite the same argument supplies the
input to `rationalFaceActionOfLevi`, which recovers the root and translation
conditions by rigidity.
