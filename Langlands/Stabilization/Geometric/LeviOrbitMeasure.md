# Product measures and orbital integrals on the central height domain

The products in Arthur, *A stable trace formula III*, §3, pp. 39–41,
require orbital coordinates for tests restricted to a central height domain.
For a lift $x$ in one component $D=W.\mathrm{domain}(V,j)$, write
$G_v$ for the corresponding local group and $x_v$ for its projection.
Choose nonzero regular right invariant Borel measures $m_v$ on
$(G_v)_{x_v}\backslash G_v$. With $V$ containing all infinite places,
`OrbitalLift.productMeasure` gives the corresponding measure on $D_x\backslash D$.
The construction works for any $x$ and fixes a product normalization.

`quotientProduct` first treats an abstract homeomorphism from one centralizer
quotient to a finite product of such quotients, induced on classes by a
multiplicative map. It pushes the product measure forward by the inverse
homeomorphism. The local groups are second countable, locally compact and
Hausdorff. Their centralizers are closed, so the quotients have these same
three properties. The local measures are therefore sigma finite, and their
product is locally finite and regular. Its mass on the whole product is a
finite product of nonzero extended real numbers. Regularity and nonvanishing
pass to the pushforward. Checking on representatives intertwines right
translation with the coordinate translations, which preserve the product
measure by `measurePreserving_pi`.

Apply this construction to `orbitProduct` and the inclusion of $D$ into
$\prod_v G_v$. The orbital integrand of $g\mapsto\prod_v f_v(g_v)$ is
the product of the local orbital integrands pulled back by `orbitProduct`,
as is seen on representatives. `orbitalIntegral_product` uses preservation
of measure and `integral_fintype_prod_eq_prod` to obtain
$$
 \int_{D_x\backslash D}\prod_v f_v(g_v^{-1}x_vg_v)\,dm(g)
 =\prod_v\int_{(G_v)_{x_v}\backslash G_v} f_v(g_v^{-1}x_vg_v)\,dm_v(g_v).
$$
The identity uses the total Bochner integral. `integrable_product` separately
proves integrability given integrability of the individual orbital integrands.
The comparison with the normalization of a distribution basis requires its
measure ratios.
