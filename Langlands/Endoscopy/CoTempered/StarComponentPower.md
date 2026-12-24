# Jacquet powers for component tempered packets

`StarComponentPowerStatement` is a derived form of the induction construction for AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §§7.2–7.6. The tempered packet hypothesis through the ambient degree is `LocalSystem.ComponentTemperedInput`. This allows the index-two abelian case, where changing the center used for temperedness can matter.

The three conclusions use pairing bijections and the finite spectral comparison in range.

* `StarComponentPower.Row` uses `StarRowLemmas`, a common field, an Aubert assignment with row models and a full Weil basis to choose labels in a marked case. It matches every table with those labels satisfying the previous power condition to a `StarPowerRow`.
* `StarComponentPower.Table` uses `StarPowerLemmas`, the Jacquet criterion, the block catalog, compatible tempered labels and `StarPowerGeometry`. It gives a table on the degree restriction with the specified labels, actual Jacquet multiplicities and the previous power condition.
* `StarComponentPower.Steps` uses the joint induction lemmas, power lemmas, bounded initial comparison lemmas, row data and `StarPowerModels`. It gives the packet induction steps for the restricted system. These cover the almost supercuspidal equation, detection by derivatives, the two decreasing cases and the mixed case. The geometric models and hypotheses of these implications are still required.
