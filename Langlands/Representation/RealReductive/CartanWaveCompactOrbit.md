# Compact translates of the shifted wave convolution

`CasimirForm.shiftedWaveConvolution` is the linear map sending a distribution $a$ in the $K$-finite distribution algebra to its left convolution with the Cartan wave kernel of profile $α$ and shift $1-2λ$. The parameter $λ$ is real. The choice of shift comes from `casimirWaveAverageOnTests`. The construction lands in the bi-$K$-finite tests for every $a$.

The wave kernel commutes with compact translations by uniqueness against smooth tests and covariance of the wave average. For a compactly supported distribution in the finite algebra, span its right translates by finitely many operators and sum their finite left orbit spans. Applying those operators to the inverted kernel and inverting again exhibits all the compact translates of the convolution in a finite-dimensional space.

The support is contained in the Cartan tube of radius `α.radius` by `tsupport_leftDistributionConvolutionTest_cartanWaveKernel_subset`. If right multiplication by the compact Casimir acts on $a$ by $λ$, and $q$ solves the full Casimir equation with eigenvalue $z$ on the tube of radius $1+(α.\mathrm{radius}+1)$, the integral of the convolution against $q$ equals the transform of $α$ at $z$ times $(a q)(1)$. The kernel integral identity reduces this formula to `distribution_at_one_wave_of_local_casimir`.
