# Scalar spherical coefficients for a finite product of groups

For a representation $\pi$ by continuous linear operators on a complex inner
product space, `HasScalarFixedPairs π K` means that for each $g$ a single
scalar $b_g$ satisfies
$$
  \langle y,\pi(g)x\rangle=b_g\langle y,x\rangle
  \quad(x,y\text{ fixed by } K).
$$
This condition allows a zero fixed space. On a complete space it follows
from `HasScalarCompression` by applying the scalar operator identity to
`heckeOp`, since orthogonal projection leaves the pairing with $y$ unchanged.
It passes to another action on the same space whenever every operator of the
new action occurs in the first and the new fixed space lies in the first.

`ScalarOnFixedPairs.of_product` applies to a homomorphism from a finite product
to the acting group. Each factor acts on the same space and has scalar pairs
at a level whose fixed space contains the common fixed space. The proof
truncates a tuple to a finite subset of factors. On inserting a factor, the
other factors commute with its level, so their product still sends $x$ to
a vector fixed by that level. The new scalar identity and the induction
hypothesis now multiply. This argument gives the product step for the
blockwise power subgroup in `ScalarOnFixedPairs.of_levi_power` without a
choice of tensor decomposition.
