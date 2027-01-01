# Standard block Levis of p-adic general linear groups

`TorusGeneration.linear` proves the generation property of `IntegralDescent`
for `ClassicalTits.Linear.frame`, its level attached to any `BlockShape`, and
the actual block Levi subgroup. The parameter can be any nonzero field
element of strictly positive order. `linear_uniformizer` specializes the
result to the canonical uniformizer. The conclusion allows taking a positive
power of each Levi element.

This is a type A input to comparison of height characters in the reduction
of AGIKMS v3, Theorem 1.8.1, §§2.1–2.3. It specializes `CompactPower` by
using the block model of `TitsLinear` and the local field order.

For each block, `blockAxis` assigns one to its coordinates and zero to the
others. The Galois action is trivial. Each positive Levi coroot is a
difference of coordinates within one block by `TitsLinearProof`, and so
annihilates this vector. `read_block` computes the matrix of the element
with one scalar block and all other blocks equal to the identity. Its entries
are those of the torus element with this cocharacter, including vanishing
entries between distinct blocks.

The order kernel is the compact set of units of normalized absolute value
one by `ord_eq_zero_iff_normalizedAbs` and `isCompact_normalizedAbs_eq_one_units`.
The scalar homomorphism is continuous by continuity of the diagonal maps on
the unit and its inverse. Compose with the single-coordinate map and the
continuous block embedding. Now `TorusGeneration.blocks` applies, and
surjectivity follows from `BlockShape.leviEquiv`.
