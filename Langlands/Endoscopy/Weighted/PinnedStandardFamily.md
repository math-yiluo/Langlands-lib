# Standard barred expansions at auxiliary nodes

In the setting of Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §§5.3–5.4 and §6.3, a descent of the transferred sum also
enters the computation of an ordinary value before stable subtraction.
This module gives the two computations with a common choice of
normalization on the Lie side.

`PinnedStandardFamily` collects the pinned Levi, ambient integral
formulas, surviving classes and exponential positions for a fixed
regular argument. The positions may have different centralizers.
Each carries the transfer data, barred faces, and standard geometric
charts used in `Transfer.transferred_standard`. In particular,
the barred stabilizers give their largest compact subgroups mass one.
The theorem `transferred` applies that calculation to give the
ordinary Lie sum multiplied by the mean of the reciprocals of the
positive covering index ratios. When the ratio is constant,
`coefficient_of_constant` reduces the mean to its reciprocal using
positivity of the number of surviving twists.

For an `AuxiliaryArgument`, `StandardLift` specifies a central
translate satisfying the unit height test and identifies the translated
finite coefficient row with the transfer row multiplied by the central
character. It includes a pinned family for that transfer. The proof of
`raw_transfer` uses `UnitFiber.resolves` to evaluate the central average
on the singleton translate. Disjointness is automatic. The inverse
character from the average cancels the coefficient character by
`Auxiliary.LiftAt.eval`. Applying the transfer calculation gives `raw`
with the auxiliary family's own mean reciprocal volume. Compatibility
of those means across the stable tower is a separate condition.
