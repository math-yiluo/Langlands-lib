# Descending the two-block swap at fixed centers

`SingleTranslation.RealDualExteriorTogether` concerns two centered segment
quotients on unitary real discrete blocks with induced parameters. The
second segment is a singleton. Assume the upper real endpoint of the first
block's complex spectrum lies between the two real parts for the second,
including equality. Given `ExteriorStepEntry` data on both blocks, an
injective map from the reversed raised induction to the raised induction
at the same centers implies a bijective map in this direction for the
original pair.

This follows from `realDualExteriorJoint` and the comparison by compact
multiplicities in `realSegmentCompactBound`. Enumerate the original total
spectrum to obtain a common central character in both orders. In the
original order the isolated bidegree and block projections give a central
projection by `realDualExteriorProjection`. Its retraction gives the compact
bound because its kernel is killed by the central operator. In each order
`realDualExteriorLevi` realizes the target as a subquotient of the
corresponding raised induction tensored with the shifted dual exterior
power. The half-rank equality on each block is what allows either block to
come first. The given injection tensored with the identity places both
subquotients in the same module. The compact permutation gives
nontriviality in the reversed order and the comparison yields the swap.
