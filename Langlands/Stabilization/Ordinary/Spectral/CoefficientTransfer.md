# Proper and principal terms of a discrete coefficient

Arthur, *A stable trace formula I*, §7, pp. 99–101, (7.9)–(7.11) and Lemma
7.3(a), relates the coefficient and distribution constructions. Here the
comparison is performed on the character families of `Characters` at a fixed
site, radius and infinitesimal character. The ordinary coefficient on the
right of (7.10) comes from `aDisc` with zero extension.

For a proper class and a label above the source label, `factor` is the value
of a stable auxiliary character on the representative of the transfer of a
single ordinary test. In `factor_expansion`, the kernel hypotheses of
`Compatible` imply that the pulled-back character kills the common ordinary
kernel. Its expansion therefore has precisely these coordinates, as in [I]
§5, pp. 77–79, (5.6). They are multiplied without conjugation. Identifying
these evaluations with the stabilized products of local transfer factors
requires the corresponding adelic character identities.

`Lower.character_sum` uses the lower expansion restricted to stable indices at
the shifted radius. `Lower.label_sum` groups these sums over the fibre of
`push`. `Lower.proper_sum` multiplies each result by the elliptic weight
`Setting.iota` of its proper class. The outer sum has finite support on the
chosen test by `Diagram.term_summable` and its finite support proof. This
establishes convergence in the displayed order without exchanging series.

`assembled` adds the principal sum over **all** endoscopic indices in the
quasisplit case. `Lower.assembled_eq` uses `StableFamily.principal` for this
sum by applying `Lower.factors` before any support assertion at the current
site. The result equals the coefficient of the endoscopic slice. This yields
`Lower.assembled_expansion` and `Lower.assembled_eq_iff`, the latter comparing
the coefficient equality on the whole enlarged domain with (9.1) of *A
stable trace formula III*, §9, pp. 129, 131–132, above any fixed finite set of
places. The proof is conditional on the character families, compatibility
and lower support with factorization. It does not establish their realization
or the analytic comparisons.
