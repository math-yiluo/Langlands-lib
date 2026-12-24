# Normalized ordinary orbital coordinates of products on the Levi

For the passage to the global Levi in Arthur, *A stable trace formula III*,
§3, pp. 39–41, consider a test $f$ which restricts on a component of the
height domain to a product of local functions $r_i$. Fix a lift $x$ there
of an orbital class $c$. Let $a$ be the ratio of the orbital integral
using the product quotient measure to the basis distribution $D_c$, in
the sense of `DistributionBasis.OrbitalRatio`. Suppose the integrals at
the projections $x_i$ are $b_i z_i$ in the corresponding local measures.
Then `DistributionBasis.OrbitalRatio.product_value` gives
$$
 a D_c(f)=\left(\prod_i b_i\right)\prod_i z_i.
$$
Indeed, the defining ratio on $f$ identifies the left side with the
integral of the restricted test, and `OrbitalLift.orbitalIntegral_product`
factors this integral. The equality separates the normalization issue
from the product integral calculation.

`HeightDomainProducts.OrbitModel` specifies such a lift for a given
family of representatives, with $a=\prod_i b_i$. This compatibility
of the basis choices is a hypothesis. Each local formula relates the
ordinary integral of the local representative on the specified component
to the corresponding orbital coordinate. At the distinguished place
it is required only for arguments in the compact subspace.

`OrbitModel.compact` applies the preceding equality and cancels the
nonzero product of ratios. For a family of classes this gives
`orbital_compactFactors`. Finally `orbital_product` uses compact
replacement at the distinguished place, preserving the global function
and the one requested local coordinate. Thus the formula holds also for
the allowed almost compact representatives. This calculation concerns
ordinary orbital vectors and imposes no regularity on the lift. Other
vectors of the invariant basis require a further argument.
