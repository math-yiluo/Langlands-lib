# Scalar cocharacters in split types B and C

For a standard Levi in the split odd special orthogonal or symplectic group,
`splitBCAxis` is the cocharacter that acts by a scalar on a chosen general
linear block, by its inverse on the paired block and trivially elsewhere.
It is `CentralBlocks.block` at the first slot of the chosen interval. Positivity
of the interval width gives this slot even when other blocks have width one.

`read_splitBC` computes the matrix in the standard frame for every unit π of
the field. The argument extends the calculation at −1 in `GLBlocks.read_scalar`.
Evaluate the split cocharacter in the Levi using `BC.geometry`, then apply
the inverse of `SplitBC.LeviBlocks.leviEquiv`. The block exponents are one on
the chosen interval and zero on the other intervals and in the middle. The
inverse equivalence therefore returns exactly the single scalar and the
identity of the smaller group. Applying the forward equivalence identifies
its matrix, including the contragredient block.

`splitBC_of_residual` applies `TorusGeneration.residual` to this calculation
when π has positive valuation. It assumes that compact subgroups generate the
smaller classical group. This supplies the block part of the generation
criterion for unramified characters in the reduction of AGIKMS, Theorem 1.8.1,
§§2.1–2.3, with the normalization of §1.7 and Arthur, *The Endoscopic
Classification of Representations*, §2.3. The matrix calculation is derived
from the split model in `TitsSplitBCGeometryProof` and `SplitBCLeviProof`.
