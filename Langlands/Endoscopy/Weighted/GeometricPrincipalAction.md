# Principal translation in the geometric disc charts

Use the hypotheses of `OrbitCoordinates.principalEquiv` from
`GeometricPrincipal`. Thus $X$ is smooth of relative dimension
one and separated over a finite field $k$, $Y=X_{\bar k}$ is integral
with noetherian underlying space, and we have coordinates and cyclic branch
choices at all closed points of $X$. The commutative group scheme $H$ is
affine over $X$ with smooth pullback to $Y$. Fix orbit coordinates $T$ and
an identification of the further pullback to the family on the self-test of
$Y$ with a group scheme $K$ there.

Let $A$ be a Frobenius centralizer on the cyclic centralizer adeles whose
principal subgroup is the one given by $T$. The group `A.Principal` acts
on a geometric truncation. Its elements are principal adeles viewed inside
the group of lifts. Since the principal subgroup lies in the lifts,
forgetting this extra membership is an isomorphism. Composing with the
subgroup identification and `principalEquiv` gives `actingPrincipal`,
an isomorphism to the rational sections of $K$. By `actingPrincipal_apply`,
restricting the section to a geometric puncture gives `sectionAt` applied
to the corresponding branch entry.

Now take a Higgs parameter and a reference Higgs pair on the geometric
family. Take $K$ to be the pullback along the parameter of a commutative
group scheme locally of finite presentation on the parameter space. Fix
stabilizer evaluation and `DiscBranchCharts` for the geometric coordinates,
the chosen closed disc frames and the given local orbit tests. Require the
branch assigned to each closed point by the charts to map back to that
point under `branchPoint`.

`embeddingAt` sends an element of the local centralizer to the ambient local
group by `sectionAt` and translation at the reference field in the disc
chart. Suppose this homomorphism equals the local orbit embedding at every
closed point. Then `embed_actingPrincipal` identifies the adelic embedding of
each acting principal element with `principalTranslation` of its rational
section. The proof compares the two entries at every branch using the
restriction formula. With the parameter group also affine and flat and
the structure group smooth and affine, `matches_actingPrincipal` follows
from `matchesPrincipal_of_embed`. This supplies the compatibility required
to transport the principal action to the Higgs fibre.
