# Central elements bounded outside a finite set have height zero

The source is James Arthur, *A stable trace formula III. Proof of the main
theorems* (`arthur-stable-trace-formula-III`), §2, p. 16. There
\(Z(G)_{V,o}\) is the group of rational central elements \(z\) such that
\(z_v\) is bounded, that is, lies in a compact subgroup, at every place
\(v\notin V\). For \(z\in Z(G)_{V,o}\) Arthur sets \(f_z(x)=f(zx)\) for
functions \(f\) on the height domain \(G_V^Z\), and defines
\(I_{z,\mathrm{unip}}(f,S)=I_{\mathrm{unip}}(f_z,S)\) and its endoscopic and
stable analogues. Arthur does not state it separately, but the definition
needs \(zx\) to lie in \(G_V^Z\) when \(x\) does. This module proves that
fact. The reason is the product formula: the height of \(z\) over \(V\)
equals the global height of the rational point \(z\), which is zero, minus
the local heights at the places outside \(V\), which vanish because \(z_v\)
lies in a compact subgroup there.

The objects used are the following. The centre `GlobalCentre G`, the
subgroup `GlobalCentre.boundedOutside V` (Arthur's \(Z(G)_{V,o}\)) and the
translates `GlobalCentre.translatePoint`, `GlobalCentre.translate` are in
`Langlands.Stabilization.Geometric.KGroupCentre`. The local and global
heights `GlobalKGroup.localHeight`, `GlobalKGroup.height` and the height
domain `GlobalCentralTorus.domain`, `GlobalCentralTorus.Domain` are in
`Langlands.Stabilization.Geometric.HeightDomain`. The boundedness
condition `GlobalKGroup.BoundedOutside` (membership in a compact subgroup
at every place outside \(V\)) is in
`Langlands.Stabilization.Geometric.OrbitalClasses`.

## Bounded points and compact subgroups

`Component.IsBoundedPoint` says that all powers of a point lie in one
compact set. Over a Hausdorff topological field, `Component.isBoundedPoint_iff`
shows that this is the same as lying in a compact subgroup. In one
direction, take the closure of the cyclic subgroup, which is a closed subset
of a compact set. `Component.t2Space_points` gives the Hausdorff property
of the point topology that this needs. The instance `AtPlace.t2Space` records
that every completion of a number field is Hausdorff.

## Localization and the adelic coordinates

`ComponentLocalization.toPlacePoints_onPoints` says that localizing a
rational point \(x\) of a global component at \(v\), then passing to the
coefficient model of the completion, gives the \(v\)-coordinate of the
diagonal adelic point of \(x\). `ComponentLocalization.continuous_toPlacePoints`
shows that the passage to the coefficient model is continuous for the point
topologies. It is the composite of three continuous maps: the functoriality
of rational points under the isomorphism of the localization, the
base-change comparison `baseChangeCoeffContinuousMulEquiv`, and the identity
comparison `AtPlace.equiv` (`AtPlace.continuous_equiv`).

## Local norms on compact subgroups

`nnrealUnits_eq_one_of_mem_compact` says that a compact subgroup of the
positive reals is trivial. If \(u>1\) were in it, its powers would be
unbounded. Hence the local norm of a rational character is \(1\) on every
compact subgroup of the points at a place
(`AdelicGroupPoints.localCharacterNorm_eq_one_of_mem_compact`).

## The height of a bounded rational point

`AdelicGroupPoints.sum_characterLog_ofPlace_eq_zero` is the adelic
statement. Let \(a\) be an adelic point with trivial logarithm whose
coordinate at every place outside \(V\) lies in a compact subgroup. Then the
logarithms of the points \(\mathrm{ofPlace}_v(a_v)\), \(v\in V\), add up to
zero. The proof runs by induction over finite sets \(s\) of places. It
constructs an adelic point \(c_s\) whose coordinates are \(1\) on \(s\) and
agree with \(a\) elsewhere, and keeps
\(\log c_s+\sum_{v\in s}\log\mathrm{ofPlace}_v(a_v)=\log a\) (the step
multiplies by \(\mathrm{ofPlace}_v(a_v)^{-1}\)). For \(s=V\), every local
norm of \(c_V\) is \(1\). This is clear on \(V\), and outside \(V\) it is
the previous section. So the product formula
`coe_characterNorm_eq_prod_localCharacterNorm` puts \(c_V\) in the norm-one
subgroup, and \(\log c_V=0\).

`GlobalKGroup.height_rationalAt_eq_one` applies this to the diagonal adelic
point of a rational point \(x\) of a global component with
`G.BoundedOutside V i x`. Its logarithm is zero by `characterLog_rational`.
So `G.height V i (G.rationalAt V i x) = 1`; the height is written
multiplicatively. No hypothesis on the archimedean places is needed.

## Central elements

`GlobalCentre.atComponent_index` says that the image of a rational central
element in the localization of the global component \(i\) is the
localization of its image in that component. It follows from the
compatibility `GlobalCentre.localizes` and the naturality of scalar
extension `GaloisPointComparison.rationalExtend_map`. Hence
`GlobalCentre.atIndices_indices` holds: on the tuple of local components
labelled by \(i\), a rational central element is the diagonal image of a
rational point of \(G_i\). With `Component.isBoundedPoint_iff`, elements of
`C.boundedOutside V` satisfy `G.BoundedOutside V i` in every global
component (`GlobalCentre.boundedOutside_onPoints`). They therefore have
trivial height (`GlobalCentre.height_atIndices`). They lie in
`Z.domain V j` for every central torus `Z` and every tuple of local
components `j` (`GlobalCentre.atIndices_mem_domain`). For `j` this uses the
global index chosen in the definition of `GlobalCentralTorus.domain`.

## Translation of the height domain

`GlobalCentre.translateDomain Z V z` is left translation by
\(z\in Z(G)_{V,o}\) on `Z.Domain V`. It is well defined by the previous
section, and `GlobalCentre.translateDomain_point` shows that it restricts
`GlobalCentre.translatePoint`. It is an action
(`GlobalCentre.translateDomain_one`, `GlobalCentre.translateDomain_mul`).
`GlobalCentre.translateFun` is Arthur's translate \(f_z(x)=f(zx)\) of a
function on the height domain. `GlobalCentre.translateLinear` is the same
map as a \(\mathbb C\)-linear map on complex-valued functions.
`GlobalCentre.TranslationInvariant C Z V S` is the condition that a space
\(S\) of complex functions on `Z.Domain V` contains \(f_z\) whenever it
contains \(f\), for every \(z\in Z(G)_{V,o}\). This is what Arthur's
definition of \(I_{z,\mathrm{unip}}(f,S)\) requires of the space of test
functions.
