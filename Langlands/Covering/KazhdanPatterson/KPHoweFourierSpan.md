# Finite span on a common neighborhood from uniform Fourier vanishing

`kpHoweFourierSpan` is a family version of the restriction argument of `SubgroupCharacteristicHoweRestriction`. Suppose the fixed algebra and subgroup satisfy `SubgroupCharacteristicConicFiniteness`, and fix a scalar of norm greater than one. There is a characteristic cone parameter $\delta>0$ with the following property for any compact open additive lattice $L$ and frequency bound $b>0$.

Consider distributions whose Fourier transforms are invariant under conjugation by the subgroup and vanish on the indicators of $x+L$ for $\|x\|>b$ outside the characteristic cone of parameter $\delta$. There is a common compact open subgroup $J$ on which the original distributions have finite-dimensional span when restricted to tests supported in $J$.

Choose a lattice $M$ containing $L$ from conic finiteness. Enlarge the frequency bound until the norm and characteristic size of each center outside the cone are constant on the entire $M$-coset. The coset decomposition lemma `latticeCosetTest_eq_zero_of_le` then propagates vanishing to the larger lattice. The restrictions of the Fourier transforms to the $M$-invariant tests lie in one finite-dimensional space $W$.

Take $J$ to be the annihilator of $M$. A test supported in $J$ can be reflected and Fourier transformed to obtain an $M$-invariant test by double annihilation. `kpHoweFourierSpace` is the image of $W$ under the dual of this test map. Fourier inversion gives each original restricted distribution as the image of its restricted transform scaled by the reciprocal of the positive inversion constant. Finite dimensionality follows by linearity.
