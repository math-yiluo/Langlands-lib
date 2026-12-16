# Compact unit transfer from the spherical unit identity

The local hypothesis `KPUnitHeckeComparison` is expressed using functions with central characters. `kpCompactUnitTransfer` deduces `KPTameUnitMatch` for the compact unit functions of an integral splitting in any positive rank, given the Steinberg data, normalized splitting, diagonal law and that unit comparison. The compact functions are the indicator of the integral subgroup and its anti-genuine counterpart on the cover. This deduction introduces no coprimality condition on the rank and the degree.

## An auxiliary character

`KPUnramifiedCoefficientExtension` expresses that a character of the covering center restricts to the given coefficient character and is trivial on the intersection with the split level. The embedded coefficients meet the splitting subgroup only at one, since projection is injective on the latter. Apply `CommutatorTwistModel.exists_extend_character` on the center with this intersection as the subgroup to kill. Its commutator condition follows from centrality. This gives `exists_kpUnramifiedCoefficientExtension` for any local splitting as in the definition.

## Passing to compact units

Pull the auxiliary character back along the scalar power section. The diagonal cocycle law makes this a character, and `kpSphericalLinearCharacter_unramified` shows it is trivial on integral scalars. These two triviality properties yield normalized spherical coset functions at one. Apply `KPUnitHeckeComparison` to this pair. At integral arguments, `kpHeckeIntegralIdentity_unit_iff_integralUnitFunctions` replaces both functions by the compact units without changing the orbital identity. Finally `kpTameUnitMatch_of_integral` transports the result to conjugates and uses vanishing when there is no integral conjugate. The resulting identity is on the entire regular-power locus.
