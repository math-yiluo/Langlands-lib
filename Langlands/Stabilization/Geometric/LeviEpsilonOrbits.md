# Orbital integrals on the height restriction of an epsilon representative

Arthur, *A stable trace formula III*, §3, pp. 39–40, uses products of local Levi distributions to evaluate the epsilon terms. This module compares these products with actual integration on the central height domain for rows represented locally by orbital integrals. The comparison keeps the ratio between an integral and a basis coordinate explicit.

Let \(O_i\) be the local orbital test spaces, embedded by \(r_i\) in functions on the local multiple groups. In `LeviEpsilon.functions` one takes the span of products with one exceptional factor in \(A_v\) and the other factors in \(B_i\), using representatives from the local embeddings. The global functions live on the full product. The map `regular` uses injectivity of each embedding to compute the array of regular orbital values.

`functions_induction` lifts span induction through the linear map regrouping the components. In the generator case, choose preimages under the embeddings and insert the exceptional test in the tuple of ordinary tests. This retains both the membership of the exceptional factor and that of every other factor. Applying the product formula for `distributionProduct` on these generators proves `distribution_regular`, the identity property of the transformation by the regular local rows on this image.

Fix a point \(x\) of a component of the height domain, local quotient measures \(m_i\), and units \(b_i\). An `OrbitalRow` requires convergence on the local tests and identifies each raw orbital integral with \(b_i\) times the selected value of \(N_i\) on the orbital class. Here \(N_i\) is a linear map on the local quotient. When all infinite places are included, `OrbitalRow.integral` gives convergence on the restricted function and the equality

\[
 O_x^{\mathrm{prod}}(f|_{M_V^Z})
   = \left(\prod_i b_i\right)
     \operatorname{distributionProduct}(O,N)(\operatorname{regular}(f))(q).
\]

On each generator, the homeomorphism of centralizer quotients and its product measure give convergence and factorization by `LeviOrbitMeasure`. Multiplying the local identities separates the units. The integral of a sum is computed using the two convergence assertions carried by the induction hypotheses. Scalar multiplication and zero follow from the corresponding identities of orbit functions and integrals.

`OrbitalRow.invariant` assumes the restriction belongs to the given test space and the product measure represents the specified orbital class with ratio \(\prod_i b_i\). The defining identity of `DistributionBasis.OrbitalRatio` then allows cancellation of this unit. The comparison does not establish this normalization for a prescribed global basis or represent arbitrary geometric distributions by individual orbits.
