# Multiplying local expansions in product charts

`tensorGerm` takes the two neighborhoods for a fixed pair of
representations. Inside their product, `localTensors` starts with a finite
tensor decomposition of a test on the Lie algebra. The projections of the
support are compact and open. Cutting each factor down to the corresponding
projection preserves the sum, since outside the product of the projections
both sides vanish. It also puts the factor tests inside the individual
neighborhoods and chart domains. `GermDilation.transport` extends them to
tests on the groups. The defining equation of `InChart` on the product
chart and vanishing outside its range give a decomposition of the original
group test by these same pairs.

The proof forms the product additive Haar measure and checks symmetry and
nondegeneracy of the orthogonal sum, testing nondegeneracy on each summand.
`externalTrace` computes the group character as a sum of products.
On the Lie side `bicharacterFourier_prodBilinForm` factors the Fourier
transform on each pure tensor. The product of the two germ sums expands
into the four sums in `tensorGermData`, as shown in `germSum_tensor`.
The individual germ identities therefore give the expansion on the whole
test. Finally, square dilation carries pure tensors to pure tensors and
the radii multiply with exponents adding. `homogeneousTensor` extends this
calculation by linearity and a finite tensor decomposition.
