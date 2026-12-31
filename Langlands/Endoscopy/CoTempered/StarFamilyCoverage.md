# Family data for a covered one-block count

`StarFamilyCoverageStatement` applies the bounded family reduction to the one-factor argument of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Corollary 6.5.2 and §§7.2–7.6. This is a derived implication for a count on the restriction to the degree of the ambient group. The implication itself needs neither realization of that count nor a bound on the number of GL factors. Those restrictions enter when the diagram is used.

Assume the lower-degree and early component claims, the common field, Aubert family and row models, the endpoint, spectral and tensor hypotheses, the determinant, measure, action and sign conditions, cuspidal trace and Weil boundedness, and coverage of the tempered irreducibles in range. On the restricted table assume the standard Levi and MVW inputs, admissibility and `StarComponentInputs`.

For the specified count, replace `StarFamilyReduction.Data` by `StarDirectModels` inside `StarDiagramCoverage`. The ordinary alternative carries the family data and a `StarOneDiagram`. The other alternative already carries `ComponentOneDiagram`, including its scalar equation. The implication preserves this alternative and does not produce its scalar equation. In particular it makes no deduction of full temperedness for the split residual plane.
