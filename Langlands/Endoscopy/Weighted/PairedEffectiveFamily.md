# Local Lie families on a quotient of the monodromy group

Suppose a normal subgroup of the group presenting the unramified action acts trivially on the root datum. `ActionQuotient.localLevi` and `ActionQuotient.family` retain the ambient and Levi groups, integral model, parabolic charts, pinnings, representatives and measures. The composite action of the absolute Galois group is unchanged, so the regular parameters and the Cartan coordinates in the representative condition agree. Integrality and both parts of the quasi-split condition are preserved, as is the compact normalization of the centralizers.

## Weights and values

By `ActionQuotient.flat`, evaluation on rational characters has the same domain after identifying the two fixed subspaces. This identification carries the lift of each height to the original lift, by uniqueness under evaluation. The ambient fixed centre also stays the same. Applying `LocalLieFamily.weight` gives equal projected hull volumes at every representative. The discriminant, lattice test and quotient measure agree class by class. Equality of integrands therefore proves `ActionQuotient.value` for arbitrary coefficients.

Apply this argument to each induced system using `induced_kernel` and the row map of `PairedEffectiveAction`. The positive subgroup of a stabilizer and its measure depend only on data retained in the construction. This gives `positiveRow`, and the equality of the two stable recursions gives `positiveStable`.

## Application to the paired identity

`pairedLocalIdentity_of_effective` reduces the full paired identity to comparison of positive stable values at corresponding integral parameters when the presenting group has order prime to the characteristic. The hypothesis of this reduction uses paired toral representatives. Starting with the specified matched measures, `PairedAt.positive_iff` cancels the common positive factor. Passing to the effective quotient preserves each positive stable value and the fixed coroot coefficient. Its group order satisfies the required bound by `effective_good`. The comparison of positive values for this smaller group remains a hypothesis.
