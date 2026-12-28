# Support of the plain expansion on the bounded stable lifts

This step in deriving (2.11) of James Arthur, *A stable trace formula II. Global descent formulas*, §2, pp. 26–27 uses the stable part of Theorem 1.1 at trivial central data. It works one extended label at a time before grouping the labels for central integration.

`TrivialQuotient.PlainStableRows` specifies a quasi-split group, the Weyl condition, membership of the coefficient family in the resolved system, and a stable base and sum for each admissible stable elliptic label. `Valid` assumes (1.9) for those presentations and the noncentral vanishing of extended elliptic coefficients off the stable elliptic set. The test must be admissible and its evaluations at central labels outside the stable subset must vanish. In particular this latter requirement is on tests, and makes no assertion about central coefficients.

`Valid.stable` uses the two factors of a nonzero residual term. Localization of its nonzero evaluation gives admissibility. The support theorem for the resolved coefficients gives extended ellipticity. At a central label the test condition forces stability. At a noncentral label it follows from the assumed vanishing.

`Lifts` restricts the matching stable fibre to nonzero indicators. Its representatives are elliptic and bounded outside the specified set. With simply connected derived group, connectedness of semisimple centralizers gives at most one class in the matching fibre since the set contains an infinite place. For a contributing lift `residual_eq` evaluates (1.9) at that class, obtaining the absolute weight times the descendant stable unipotent coefficient and the test evaluation. If no class contributes, every summand of (1.9) is zero, even when the matching fibre is nonempty.

`from_support` gives a unique contributing lift for every nonzero residual term on the full extended basis. `expand` writes the residual term at any extended label as a sum over `Terms`, which combines admissible stable ellipticity and the nonzero-indicator condition. This sum has at most one index. The empty case follows by contraposition from `from_support`.
