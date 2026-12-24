# Common stable tests for the original-place factors

J. Arthur, *A stable trace formula I. General expansions*, §10,
pp. 139–140, takes a common test value $f^{R'}(\sigma')$ outside a
sum over endoscopic extensions. For a Levi coming from the original
group, this value is identified with $f_M^{\mathcal E}(\delta)$.
This module gives a sufficient local transfer criterion for this step,
including the projection to the identity part used in the unipotent
comparison.

`ConstantTerms.factor` records the test itself for the full group and
the chosen constant term for a proper Levi. It retains the extended
index of the original factor exactly when the part passes the relevant
identity test. `Matched.flagFactor` does this on the transferred test
of a proper auxiliary group or on the original test for a distinguished
flag. The two `factor_eval` lemmas identify their evaluations with the
values used in `MatchesTerms`.

`OriginalFactor.Represents` relates this data to a stable test with a
stable index. A stable index can be used directly. For a transferred
index, the relation requires matching tests and the basis transfer law
`AuxiliaryTransfer.MatchesBasis` of the auxiliary model. Either route
allows a change of stable test representative by a stably null test.
An absent index gives zero, as does transfer to a stably null test.
`Represents.eval_eq` proves these assertions by applying the transfer
law and the kernel condition defining the stable basis.

`CommonTransfers` requires a common representative for the product
occurrences and flags in each orbit. It allows an omitted product with
a ramified integral and an omitted flag with zero added-place integral.
Otherwise omission requires the zero case of `Represents`. Comparing
with the representative product in each orbit proves `MatchesTerms`.
`TestLaws.matchesTerms` uses the tests and constant terms chosen by
`TestLaws.matched`. The existence of common transfers for these choices
is an explicit input about transfer and constant terms. The argument
does not establish that geometric compatibility for all groups.
