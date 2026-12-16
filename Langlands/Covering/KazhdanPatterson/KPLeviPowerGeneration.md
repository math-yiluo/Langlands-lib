# Scalar generation of the covered Levi and the product of block covers

`IsKPLeviPowerMap B n π α` is a common description of two homomorphisms into covers of the linear Levi of shape $B$. The projection $\pi$ is surjective, the image of $\alpha$ is precisely the preimage of matrices with each block determinant an $n$th power, and lifts of the centre of the linear Levi commute with that image.

With `KPMezoAssumptionOne n r c`, `IsKPLeviPowerMap.generation` proves `KPScalarGeneration α`. Indeed every block size $m$ is positive and at most $r$, so it is coprime to $n$ by the assumption when $m>1$ and automatically for $m=1$. For a block of determinant $a$, take $u,v$ with $nu+mv=1$. Multiplying on the right by the inverse of the scalar $a^v$ changes the determinant to $(a^u)^n$. Lift the tuple of correcting scalars through $\pi$. The corrected element belongs to the power image and the lift commutes with that image. Over a nonarchimedean local field with $n$ nonzero in the field, `finiteIndex` also proves finiteness of the index by mapping into the product of the finite determinant quotients.

For the Kazhdan–Patterson block cocycles with the specified torus law, skew pairing and exponent conditions, the file verifies the description for two maps on `blockCoverPowerSubgroup`.

* `block_isKPLeviPowerMap` treats the inclusion into the product of block covers. It applies `centerPreimage_le_centralizer` in each coordinate.
* `ambient_isKPLeviPowerMap` treats `ProductDetection.powerBlockHom` into the covered Levi, given a comparison of cocycles and positive block count. Surjectivity onto the power subgroup comes from the power presentation. To check commutation, lift the two elements to the block model by `toMonoidHom_coveredLeviBlockProjection`, apply `blockCenterPreimage_le_centralizer` there and map the equality back.

`powerBlockHom_projection` identifies the two projections on common power elements by injectivity of the linear Levi embedding. These results provide the group hypotheses for reversing and averaging intertwiners of restrictions.
