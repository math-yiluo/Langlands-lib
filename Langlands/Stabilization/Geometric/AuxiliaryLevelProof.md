# Evaluating the auxiliary difference on a fixed test

`auxiliaryLevel` proves `AuxiliaryLevelStatement`. The argument implements
the substitution in James Arthur, *A stable trace formula I. General
expansions*, §10, p. 139, immediately before the application of Lemma 10.2.

First `residual_on_stable` uses `geometricExpansion` to sum a residual
form over its covering set. If every nonzero summand belongs to the stable
basis, the indicators of the covering set and of that basis agree after
multiplication by the summand. This proves the formula over the stable
subtype, even when the basis is infinite.

At \(V\), a nonzero orbital summand is in the stable orbital domain by
the smaller vanishing hypothesis. A stable elliptic term is stable by
definition, and an induced stable term is stable by the restriction laws.
`original_lower` can thus apply the preceding formula and `Uses` term by
term.

At \(S\), `enlarged_lower` uses `Fits` to put the two calculations on the
same enlarged setting and unit. Elliptic coverage, admissibility on the
test and vanishing off the stable elliptic domain again restrict the sum
to the stable basis. Reindex the lower form by the specified equivalence.
Matching at \(S\) and unit transfer give the same stable test values on
the two sides. `carried_lower` transports the elliptic coefficient by
equality of the settings. Its cutoff at inadmissible indices changes no
term, since a nonzero product of coefficient and test value would imply
admissibility.

Finally the auxiliary pairing from `EndoscopicLevelFormsStatement`
identifies the regrouped second term of `gap` with this enlarged lower
form. The two identities above give the stable difference on the smaller
group. Apply `levelEvaluation` to (10.11) on that group, using its
threshold for the single fixed test \(g\). This gives the asserted proper
Levi sum for every compatible choice of constant terms at those levels.
