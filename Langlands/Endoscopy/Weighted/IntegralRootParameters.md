# Integral multiples on a root line

Let $N$ be a reductive model over a local domain $R$ with fraction field $K$. Let the closed fibrewise maximal split torus of $N$ be identified generically with the torus of a split pinning $p$. For a map $w$ from the additive group to the generic group, `PinnedOrbit.IntegralParameters` means that $w$ sends the image of $R$ to the integral points of $N$.

## A single integral value

`integral_multiples` considers a map equivariant for a root of $p$. If $w(t)$ is integral then so is $w(tz)$ for every $z\in R$. To see this, take the root datum of the split model, transport its generic fibre to the pinned torus and use uniqueness of the root datum to locate the given root. `LocalRootGroup.exists_rootParametrization` yields an integral parametrization $x$ for this root. By equivariance, `exists_scalar_of_equivariant` expresses $w$ as the generic root map of $x$ preceded by multiplication by some $c\in K$. The criterion `genericRootValue_mem_integralPoints_iff` converts the hypothesis into $ct\in R$. Multiplication by $z$ preserves this membership, so the criterion in reverse gives the result. This comparison uses the same transport of roots as `FacetHyperspecialIntegralLift`.

If two is nonzero and the positive pinned vector is primitive, `kostantRootPoints_mem_integralPoints` supplies the values at $1$ and $-1$ for the coefficient-one positive and negative Kostant maps. Since the negative root is the reflection of the positive root in itself, the preceding result applies to both maps. Taking multiples by $z$ and $-z$ respectively proves `kostant_integralParameters`.

## The geometric Lie lattice

Now let $K$ be the separable closure of a nonarchimedean local field $F$. `GeometricLie.overField` identifies rational points of the base change to $K$ with $K$-valued points over $F$. For a test pinning of an integral local Levi datum, `TestPinning.integralDirections` uses `exists_integralSplitTorus` over the valuation ring of $K$. `mem_geometricLattice_iff_split` translates primitivity into the hypothesis on the Lie lattice of this model. Thus both Kostant maps are integral on all parameters of nonnegative valuation. The adjoint action of such a model point preserves membership in the geometric Lie lattice by `LocalLevi.adjoint_mem_geometricLattice_iff` in `FacetHyperspecialRootLines`. Compatibility of the adjoint action with the Lie base change equivalence gives `IntegralDirection` for both maps.
