# Relative transfer factors on orbits of rows

The ratio and orbit invariance results for `CycleLabel` use row diagrams witnessed by a geometric datum with the [torus correspondence](../TransferFactor/ToralRelativeStatements.md). The definition of the relative factor on the orbit quotient is independent of that witness.

This construction compares [changes of regular row](RowOrbits.md) with the [cycle characters](CycleLabels.md) used for the inversion calculation of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, I.4.9, pp. 91–92. It uses the compatibility of the top symmetries with the normalized transfer factors. The argument does not require existence of orbital transfers.

`Auxiliary.geometric_project` projects a geometric twisted conjugator by the auxiliary homomorphism over the algebraic closure. `NormData.strong_geometric` transports the target conjugator in a norm chart, keeping the source point fixed. Thus the intermediate lift in a `RowMove` is strongly regular relative to the source whenever the final row is. Indeed, the central translation disappears under projection.

By the character law, the central translation and conjugacy multiply the factor by the inverse central character. If the change also uses a symmetry, [transition normalization](TransitionRows.md) supplies an additional unit, its weight on the paired lifts. The resulting scalar is independent of the source point, and the formula holds on the zero extensions (`RowMove.factor`). It cancels from

$$
\Delta(j,x)\,\Delta(j,y)^{-1},
$$

so `LocalFamily.relativeFactor` is well defined on the quotient, using the field convention for inverse at zero.

For rows matching the same regular source point $p$, assume each has a cycle label. For a rational representative $q$ with class $a$ in the geometric class of $p$, the factor ratio at $(q,p)$ equals the inverse of the positive cycle character at $a$. This follows from the bifactor equation, triviality of the relative root contribution for a row diagram and the pairing formula for the cycle. Every class has such a representative by [rational conjugacy](RowCohomology.md). Consequently the labels of two rows in one orbit are equal (`RowAt.CycleLabel.eq_of_orbit`). The converse would require an additional separation argument.
