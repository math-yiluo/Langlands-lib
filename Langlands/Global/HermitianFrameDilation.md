# Large scalar dilations of the Hermitian frame measures

This specializes `HermitianDilationBound` to the measures in `HermitianFrameExpansion`, following the scalar calculation in Weil, *Sur la formule de Siegel dans la théorie des groupes classiques* (1965), §48. Let $d$ be the dimension of the real skew subspace and $Q_a$ the Hermitian value on triples.

`exists_frame_gap` uses the image under $Q_a$ of the closed unit ball. Only finitely many rational levels lie there with finite component in a given compact set. The nonzero ones form a closed set missing $Q_a(0)=0$, so their inverse image misses a neighborhood of zero. For the box sum the compact set is the image of the finite lattice box under the finite Hermitian value. Every level of nonzero box measure belongs to this image by the almost everywhere fiber hypothesis. Splitting the sum at zero now gives a multiple of the zero chart measure plus a measure separated from the origin.

Under the simplicity and second-kind hypotheses, the real algebra has dimension $2d$. At level zero `hyperbolicChartIntegral_normalized` gives
$$
t^d\left(t^{3d}\int\phi(tx)\,d\mu_0(x)\right)=\int\phi(x)\,d\mu_0(x)
$$
for the chart measure and positive $t$ when both tests are integrable. The proof uses `integral_frameMeasure` and the quadratic scaling of the line form. For $t\ge1$ this gives `integral_frameMeasure_zero_bound` after taking norms, including scalar multiples of that measure.

If the box sum has temperate growth, so do both parts by integrability for a sum of measures. `integral_dilation_bound_add` therefore bounds the integrals of `frameDilation`, given by $t^{3d}\phi(tx)$ uniformly over $t\ge1$ and compact families of Schwartz tests. The triangle inequality gives `frameDiscrepancy_dilation_bound` for two box sums with the same finite fibers and potentially different multiplicities. This is the scalar estimate only.
