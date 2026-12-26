# Deriving the original scalar from the mixed comparison in a fixed family

The theorem `mixedScalarFamily` proves `MixedScalarFamilyStatement`. It carries out the induction step of §7.6 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin for a row with an inner presentation. The proof proceeds as follows.

The hypothesis `MixedScalar.FamilyModels` supplies the coordinates `A` together with the hypotheses for each exchanged pair. `mixedKeys`, applied to the names of `A` and the identity on labels, constructs the two exchanged parameters and presentations `P`. By `P.smaller` the degree of the first is strictly smaller than the degree of the original group, and by `P.group` the second has the same group as the first. Every key of degree at most that of the first therefore lies in the strictly smaller range of `PacketInput`, which gives the local intertwining relation `ALIR` there. Its compatibility assertion supplies counts and a realization of the induction for both presentations of `P`.

For these realizations `FamilyModels` gives the existence inputs, normalization and an inner presentation whose degree is at most that of the first key. The local intertwining relation at the inner key gives its counts and realization. `FamilyModels` then gives the row `R` and, for every finite action and every pair of tempered-member hypotheses, the ordered products and realizations.

These inputs are supplied as follows:

* The finite group is the normalizer of the first presentation. Its action on each induced space comes from the three parts of the normalization (unit normalization, natural composing translates and multiplicativity of the extension) via `multiplicativeAction`.
* The degree of each diagonal key is at most that of the original group. This uses the group equalities of the row, `P.group`, `P.smaller` and, for the first diagonal key, the residual bound `residualBound`. Both diagonal parameters are tempered, so `diagonalMembers` applies the tempered subset assertion of `TemperedInput` at the original group to the support class of each occurrence.

With these choices `FamilyRow.models` gives the `StarMixedModels` required for the ordered products and the comparisons. `mixedLiftFamily` is applied with the original Weil coordinates `Coordinates.ρ`, the block traces and catalog of `A`, the normalization, the row's Jacquet selection data and its vanishing at missing lengths. This gives the lift `StarLiftC` of the first conclusion.

`starPacketC` applied to that lift produces a smaller marked diagram, the action on its packet, the specialization, commutativity of its paths and the implication from the smaller equation to the original one. `starMixedAction` restricts the action to the marked summand. The scalar equivalence `StarCaseCLemmas.scalar` uses the specialization and the commuting paths to turn this action into the smaller equation. The implication then gives `c.X.D.Equation`.
