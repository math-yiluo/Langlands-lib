# Norm-multiplier surjectivity at a finite completion of the base field

Let \(F/k\) be an extension of number fields, let \(E/F\) be quadratic,
and let \(B\) be a central simple \(E\)-algebra with involution acting
as conjugation on \(E\). Write \(n\) for the reduced degree of \(B\).
At a finite place \(v\) of \(k\), a target point consists of a unit
of \(E\otimes_k k_v\) and a multiplier in \(k_v^\times\) whose \(n\)-th
power is the quadratic norm of that unit.

`normMultiplierTargetMap` changes coefficients in both coordinates.
Conjugation on \(E\) commutes with the coefficient map, so this map
preserves the norm-multiplier relation.

`restrictedNormMultiplierMap_finiteCompletion_surjective` applies
`PlaceTensor.fieldTensorEquiv` to evaluate the target at each completion
\(F_w\) above \(v\). The lifts from `finiteCompletionNormMultiplierLift`
assemble to a unit in \(k_v\otimes_k B\) by `PlaceTensor.placeUnitsEquiv`.
The similitude equation follows componentwise with the original multiplier
in \(k_v^\times\). The product decomposition on the center detects the
reduced norm, using `relativeNorm_naturality` to identify every component.

`restrictedNormMultiplierHom_finiteCompletion_surjective` transfers the
result to affine points of the group schemes. The two rational
specializations apply it to a second-kind involution and to its hermitian
twist, with the same target scheme.
