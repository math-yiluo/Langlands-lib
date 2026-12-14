# The translated Cartan slice on the ρ-cover

For a sorted slice weight basis, `cartanSlicePositiveRoots` consists of the negatives of the weights of its negative letters. The system of negative weights is a positive system in the opposite order by `CartanSliceDiscriminant`. Negation preserves the positive system axioms, giving `isCartanPositiveSystem_slice` in the desired order. The negative letters have distinct weights. Reindexing the sum and applying `twice_cartanSliceRestrictForm_rho` identifies the half-sum of this system with the restriction of the slice half-sum.

For full real points, a θ-stable Cartan, a lift $q=(b,z)$ to the resulting ρ-cover, and $Y$ in the Cartan Lie algebra of the norm-one group, `weylDenominator_rhoCover_slice` gives

$$
\Delta(q\,\widetilde{\exp}(Y)) = z D_b(y),
$$

where $y$ is $Y$ in the ambient Cartan and $D_b$ is `cartanSliceDenominator`. The base point of the translated lift is $b\exp(y)$ by compatibility of exponentials. Its second coordinate is $z\exp(\rho(y))$. Reindexing the finite product and using inversion of opposite root characters turns every Weyl denominator factor into one minus the corresponding diagonal entry of the group adjoint. No regularity or identity-component condition on $b$ is needed.
