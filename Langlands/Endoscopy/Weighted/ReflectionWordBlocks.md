# Rank-one and adjacent inputs for a reflection

The normalization comparison of Mœglin–Waldspurger I.6.3 (13) motivates comparing the torus cochains. This module organizes inputs to the reflection method developed in `ReflectionBlock` and `AdjacentWordData`. It works with the two normalizer words in a chosen chamber and scalar coordinates in a field.

`unit_power` lifts a nonzero scalar to a root of any positive order in an algebraically closed field. `tuple_power` makes the same choice in every coordinate. The point-torus square roots used by the ordinary test remain an explicit hypothesis.

* `PointBlock` gives reflection data and a tuple of parameters relating the two words, as in `ReflectionPinning`. `point` identifies the torus ratio with the inverse coroot at that tuple, applies `adjusted_norm`, and pulls the shift back through the chamber change.
* `NegativeBlock` gives the longest and corner matrices and a parametrization of the signed coroot carrying minus one to the constant negative tuple. `corner` uses the stability of minus one under inversion and `ChamberWords.negative` to compute the reflection value of the corrected representative.
* `PositiveBlock` gives the symmetric-square matrices, pinning coefficients and vector transport, and the root and twist actions. For a specified constant satisfying the square equation, `support` applies `ChamberWords.positive` with roots chosen in the scalar field. The same constant is used on every pair. The theorem assumes characteristic zero on this side.

The point and positive calculations assume the original reference regularity predicate admits every cochain. The block constructions leave the choice and verification of matrices and their action on pinning vectors to the particular realization.
