# The component map for a torus quotient

`Langlands.GroupScheme.Loop.TorusQuotientComponentsStatement` gives the geometric
comparison of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition
3.9.5 and Corollary 3.9.6, pp. 51–52. Take the smooth exact sequence on the
geometric disc there, with $H=J_a$, $G=(J_1)_{\alpha(a)}$ and torus quotient $C$.
The assertion applies to any such sequence of smooth commutative affine groups
over $K[[t]]$ with $K$ algebraically closed. The map $i:H\to G$ is monic and
identifies $H$ with the kernel on all test schemes. The projection $p:G\to C$
is smooth and surjective. The relative torus is allowed to be given by étale
local splittings.

The map of geometric points of framed torsor functors given by change of group
along $i$ is a homomorphism and a closed embedding with open image. It induces
an injection of component groups. For a connected generic fibre of $H$ and
relative identity component $j:N\to H$, this injection has image equal to the
image on components of change of group along $j$ followed by $i$. Thus it
identifies the component group for $H$ with the image from $N$ in the component
group for $G$.

The component groups use the final Zariski topologies on geometric points.
`picardTranslations` supplies the separate continuity instances, and
`smoothAffineGrassmannianFiniteType` supplies presentations with finite type
stages, as used for $N$. The choice of the torsor construction is expressed by
`TwistedTorsorStatement`, as in `NeutralComponentsStatement`. The comparison
uses the geometric Picard spaces themselves and does not depend on a choice of
cameral point or lattice coordinates.
