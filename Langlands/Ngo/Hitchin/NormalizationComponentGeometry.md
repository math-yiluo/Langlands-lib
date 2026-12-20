# Geometry of the components used for multidegree

`Multidegree.component_geometry` proves that the actual component schemes
in `normalizationMultidegree` are integral and proper over the ground
field, of dimension at most one and smooth of relative dimension one.
It assumes that the field is algebraically closed, that the original
scheme is proper and pure of dimension one, and that the map from the
locally Noetherian source satisfies `IsCurveNormalization`.
The properness hypothesis here follows from projectivity in
`NormalizationMultidegreeStatement`.

The dimension argument starts with `curve_dim_le`. The dimension of a
space is the supremum of the dimensions of its irreducible components.
For a pure curve this gives an upper bound of one even when the curve
is empty, and equality when a point supplies a component. For a Noetherian
scheme the upper bound also gives `finite_compl` by applying
`finite_compl_of_dense_of_topologicalKrullDim_le_one` from
`WeilConjectures.AlgebraicGeometry.Curve.GenericModelAux` to a dense open.

For `component_dim`, let $\xi:Z\to X$ be the normalization and $C$ a
connected component of $Z$. The dimension of $C$ is bounded by that of
$Z$ via the open embedding, and $\dim Z\leq\dim X$ since $\xi$ is finite,
hence integral. Choose the open $U$ from `IsCurveNormalization`.
The inverse image of $U$ is dense in $Z$, so its intersection with the
nonempty open $C$ is nonempty. This intersection maps to $X$ by an open
immersion into $\xi^{-1}(U)$, the isomorphism to $U$, and the inclusion
of $U$ in $X$. The composite is étale. By `HasPureDimension.of_etale`
the intersection is pure of dimension one, giving the reverse inequality
$1\leq\dim C$.

The inclusion of $C$ is a closed immersion by `component_closed`, since
it is an open immersion with closed image. Composing with the finite
normalization and the proper structure map gives properness. Normality
restricts to the open $C$, so its stalks are integrally closed domains.
`connectedLocallyNoetherianDomainStalksIntegral` gives integrality.
Finally `smoothOfRelativeDimension_one_of_isIntegrallyClosed_stalk`
from `WeilConjectures.AlgebraicGeometry.Curve.NormalSmooth` applies to
this connected scheme of dimension one over a perfect field.

`normalizationDegreeHom` uses these results to assemble the coordinates
into an additive map from `lineComponents Y` to the group of integer
functions on the connected components of $Z$. Each coordinate is
`componentDegree` from `Langlands.Ngo.Hitchin.LineDegreeDescent`, which
already descends through the connected family relation.
`normalizationDegreeHom_apply` identifies the coordinate on a Picard class
with the degree of its pullback along $C\to Z\to Y$. Applying this to the
class of a line bundle and using `degreeHom_classOf` gives
`normalizationDegreeHom_classOf`, the equality with
`normalizationMultidegree` as functions of the component.
