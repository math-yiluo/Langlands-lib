# An irreducible spherical image

The chamber conclusions in Labesse (1990, Proposition 6, pp. 523–524) concern
an embedding on one side and a quotient on the other. `HasSphericalImage d a`
asks for a single irreducible representation with a nonzero fixed vector,
obtained as a quotient of $I(d)$ and embedded in $I(a)$. The criterion below
derives this property under explicit hypotheses on a Levi and the source.

`DetectsQuotients` means that one Jacquet eigenvector of weight $\eta$ has
nonzero image under the Jacquet map of every nonzero intertwiner out of the
representation. Assume this for $I(d)$ and suppose every Weyl label of
$\eta$ for $I(a)$ comes from the Levi. Assume the Weyl filtrations, the
compatibility of the half-moduli, the unipotent decomposition, and the Iwasawa
and Borel pullback hypotheses of the restriction construction.

Given a map $T:I(d)\to I(a)$ nonzero on the spherical vector, compose with the
lifted projection of `PrincipalSeriesLeviProjection`. This uses a retraction
onto the irreducible spherical span in the Levi. The composite $j$ remains
nonzero on the spherical vector, and its image restricts into that span.
Any nonzero subrepresentation $H$ of its image restricts onto the entire span
by `restrict_surjective_sphericalSpan`. For $q:I(a)\to I(a)/H$, each $j(v)$
therefore agrees on the Levi with some element of $\ker q$. By
`jacquetMap_eq_zero_of_match` the Jacquet map of $qj$ kills the detecting
vector. Hence $qj=0$ and $H$ is the image of $j$. This proves irreducibility,
and the image of the spherical vector witnesses the required fixed vector.

Finally `sphericalSubrepresentationStatement_of_images` uses uniqueness from
`PrincipalSeriesFixedLine`. For an antidominant character use the embedding
of a spherical image, and for a dominant character use its quotient map.
Both transfer along isomorphisms to the unique spherical constituent.
