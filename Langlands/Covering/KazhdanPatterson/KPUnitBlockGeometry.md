# Uniform separation of translated blocks on the unit-root locus

Over a characteristic-zero nonarchimedean local field let $x$ be a Levi tuple whose block embedding lies in `compactSlopeSet r 1 1`. All its eigenvalues have valuation one in the multiplicative convention. This is a clopen condition holding at the identity, as recorded in `kpUnitSlope_nhds` using `isClopen_compactSlopeSet`.

For any block scalars $a_i$ of strictly increasing valuations let $y_i=a_i x_i$. The theorem `kpUnitBlockGeometry` proves `KPUnitBlockGeometryStatement`. The block embedding of $y$ is regular semisimple exactly when each $x_i$ is regular semisimple. In that case

$$
\Delta(\iota_B(y))\,\delta_B(y)^{1/2}=\prod_i \Delta(x_i)
$$

where $\Delta$ is `kpWeylDiscriminantFactor` and the half modulus is `leviHalfModulus`.

This is a uniform variant of the diagonalization argument in `KPContractingBlockGeometry`. Regularity of the embedded translate implies block regularity by passage to each block and inverse scalar multiplication. Conversely diagonalize each regular block in a common splitting field. The criterion `mem_compactSlopeSet_iff_diagonal` applied to the unshifted embedding shows that translation gives each diagonal entry the valuation of its block scalar. Thus entries in different blocks are distinct and strictly ordered in valuation. Within a block, distinctness follows from regularity. The ordered chamber formula `weylDiscriminant_eq_block_prod_inv_modulus` now applies. Taking square roots and using scalar invariance of each block discriminant gives the identity.
