# Determinant exponents of the standard linear Levi

For a block shape $B$ of $\mathrm{GL}_n$, `BlockModels.determinantWeights B i`
is the indicator of the coordinates in block $i$. This is the vector
underlying the [split central cocharacter](LinearGeneration.md) of that
block. Reindexing the pairing by block and position gives
$$
  \langle w_i,x\rangle=\sum_{a=1}^{B_i} x_{B(i,a)}.
$$

Suppose a Levi element $m$ has diagonal entries $t^{x_j}$ and zero
off the diagonal. The submatrix for block $i$ is diagonal too, since
the inclusion of its coordinates is injective. Its determinant is the
product of the corresponding powers. Applying the order homomorphism
on units gives `blockHeight_torus`,
$$
  H_i(m)=\langle w_i,x\rangle\,\operatorname{ord}_F(t),
$$
where $H$ is the [block determinant height](BlockHeight.md).
Each coordinate is continuous by continuity of block determinants
and local constancy of order on units.

For a uniformizer the order factor is one. The type A frame
[`Linear.realizes`](../Classical/TitsLinearProof.md) supplies the Levi
element for each split central cocharacter. Substitution into the
unramified character gives `linear_exponents`, the
[`ExponentsMatch`](ClassicalWeightData.md) condition for these weights.
The computation allows any number of blocks, including the empty
shape. It identifies the determinant parameters used for general
linear factors in AGIKMS, §1.7 and §§2.1–2.3, in the coordinates of
the adjacent parabolic comparison of Arthur, §2.3.
