# Preservation of the split levels on the Levi power subgroup

`powerBlockHom_isKPBlockLevelMap` proves the level hypothesis of `IsKPBlockLevelMap.lift_compact_tuple` at a tame place. Given normalized integral splittings on the ambient cover and the twisted block covers, any comparison of the block Levi cocycle with the ambient cocycle over the standard Levi embedding preserves the split levels on determinant-power tuples.

## Uniqueness on matrices of power determinant

`eq_of_integral_power_splittings` concerns two lifts of a common homomorphism on integral matrices of a positive rank. The kernel of the projection is central and killed by $n$, and $n$ is a unit of the ring of integers. For $x$ with determinant $b^n$, the root $b$ is a unit. Put $z=\operatorname{diag}(b,1,\ldots,1)$. The lifts agree on $z^n$ by `pow_eq_of_map_eq_of_central_kernel`. They agree on $xz^{-n}$ by `eq_of_integralSpecialLinear_splittings`, since that matrix is integral of determinant one. Multiplication gives the result.

`kpIntegralLiftAlong` composes a homomorphism preserving integral matrices with the splitting on its target. Given a homomorphism of covers above that map, `kp_mem_lift_range_of_power` compares this lift with the one obtained by splitting first and applying the homomorphism of covers. Uniqueness gives agreement on integral matrices of power determinant.

## Passage to the product

The integral criterion `leviEmbedding_mem_integral_iff` follows by looking at each diagonal block of the matrix and its inverse. It gives integrality for `ambientBlock`. The tame absolute value hypothesis makes $n$ a unit. Transfer the level condition to the product of individual power subgroups using `blockCoverPowerCoordinates`. By `Subgroup.pi_mem_of_mulSingle_mem`, it suffices to check elements supported on one block. For each such element `coveredLeviPowerEquiv_projection_mulSingle` identifies the power map with `coveredLeviBlockInclusion`, which extends to the full block cover. The preceding uniqueness argument therefore applies.
