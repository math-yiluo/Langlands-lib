# Spectral mass with one fixed factor


`KPArchBump.mass` is the integral of the pointwise norm of the bump against the chosen Haar measure. `mass_pos` gives its strict positivity.
`KPArchFactors.spectralMass_unbounded` refines `kpArchSpectralMass_unbounded` for the product tests of `KPLinearSplitTest`. Suppose the coefficient is jointly continuous, equals one at the identity and depends only on the first factor. Assume the parameter measure has compact sets of arbitrarily large finite mass and the transform of every smooth compact test is square integrable. For each fixed complementary bump and each positive real $R$, some first bump gives a product $\theta$ satisfying

$$R\|\theta\|_1^2 < |\operatorname{kpArchSpectralMass}(\theta)|.$$

Take a compact parameter set of mass greater than $4R$. The tube lemma gives an identity neighborhood on which the real part of every coefficient from this compact set exceeds $1/2$. Choose the first bump supported there. Wherever the product is nonzero its first coordinate lies in the neighborhood. Nonnegativity of the product then bounds the real part of its transform below by half its integral. The integral is positive because the product is continuous and nonzero at the identity and the measure is Haar. Squaring the bound and integrating over the compact set gives the strict inequality.

`KPArchFactors.heightMass_unbounded` applies this argument to `kpHeightSection` when the translated heights depend only on the first factor, vanish at the compact representatives, and admit a continuous shift. The shift supplies square integrability by `kpHeightSection_plancherel`. The compact parameter space with probability measure times a sufficiently long closed interval provides the large compact sets.
