# Scalar action from one diagram per new maximal presentation

`StarAmbientFamilyApplicationStatement` is a conditional reduction of the scalar relation of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Theorem 1.10.5(2). It combines Hypothesis 1.10.4 with the maximal reduction, Corollary 6.5.2 and §§7.2–7.6.

## Which presentations need a diagram?

Use the ordered Aubert, criteria, connected, orbital and matching statements. Fix the earlier component results, tempered pairing bijections, endpoint, even action, determinant data, common field and Aubert family with its labels, tensor and twist comparisons, Weil choices and spectral hypotheses as in `StarCoveredFamilyApplication`. The ordered model data, reflection comparisons and selected tests concern the table cut at the degree of the original group.

Given `StarComponentInputs` for that table, take a co-tempered parameter on the original group which is not tempered. For each one-block presentation of this key it suffices to give **one** system of realized counts with one of the following two comparisons.

* The ordinary comparison uses `StarOneDiagram` and the hypotheses for the bounded induction of `StarFamilyCoverage`. These include measure regularity, sign compatibility, the cuspidal trace, Weil boundedness, coverage of tempered irreducibles, standard Levi data, `InitialMVW.Inputs`, admissibility and `StarFamilyReduction.Data`.
* `ComponentOneDiagram` includes the equation for its selected component-tempered rows. It does not require the ordinary family assumptions.

The ordinary MVW assumption still requires full temperedness for all good-parity tempered packet occurrences on the bounded table. A split-plane occurrence as in Example 4.4.7(1), p. 92, can therefore preclude the ordinary alternative even when no diagram is needed for that occurrence itself. The component comparisons remain hypotheses here.

## Conclusion

On the original assignment `StarDistinguishedAt` holds throughout the range, including every realized count and splitting, and `Scalar` holds at every co-tempered parameter of the original group. This is a statement of scalar action on the summands. It does not assert the distributional implication or the existence of diagrams at keys covered by the prior relations.
