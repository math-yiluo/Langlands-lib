# Relative quasi-splitness of pinned forms

`Langlands.Ngo.pinnedForm` proves `PinnedFormStatement` from [Form](Form.md).
For any field $k$, scheme $X$ over $k$, based root datum $D$ and étale right
torsor under its based automorphism group, every supplied pinned form is
reductive over $X$ and admits a relative Borel subgroup. The argument uses
the charts of the supplied form. It requires neither an affine base nor a
finite group of based automorphisms.

## Descent in the frame charts

`TwistedGroup.isReductive` applies to any twist of a reductive group scheme
$Y$ by a discrete group acting by automorphisms. Choose an étale cover on
which the torsor has frames. In each chart the group is isomorphic to the
pullback of $Y$ and hence reductive. Smoothness and relative affineness
descend along this cover. For each point, a chart whose image contains it
then supplies the base change required by `IsReductive.of_pointwise_baseChange`.

`TwistedGroup.isRelativeQuasiSplit_of_invariant` starts with a closed
relative Borel inclusion $j\colon H\to Y$ whose range as a subgroup functor
is preserved by every element of the acting group. On each member of the
cover, compose the pullback of $j$ with the frame isomorphism. These maps are
closed relative Borel inclusions by base change and transport.

To compare their ranges, `mem_chart_range_iff` uses `chartIso_apply` and the
base change equivalence on points. A point lies in the local range exactly
when its coordinate in the restricted frame factors through $j$ over $X$.
Two frames on a test scheme differ by a locally constant function. On each
open fibre of that function the chart transition is the action of a single
group element, which preserves the range. Since $j$ is monic, factorization
through it is local for open covers. Thus `changeFrame_mem` transfers
membership between frames even on disconnected test schemes. Naturality of
the inverse chart now gives `matching` for every morphism of tests over $X$.

`SubgroupFunctor.isClosedRepresentable_etaleDescentSubgroup` gives an actual
closed subgroup over $X$ with these local ranges. Equality of monic ranges
transfers the relative Borel property to each pullback of this inclusion.
`IsRelativeBorelSubgroup.of_etale_cover` proves it globally.

## The Borel fixed by the pinning

Apply this construction to the negative Borel of `splitPinning D k`.
`SplitPinning.isGeometricBorelSubgroup_negativeBorelHom` gives its geometric
Borel property over $k$. It is therefore a relative Borel over the field
spectrum and stays so over $X$. Each transition comes from the pinned lift
of a based root datum automorphism via `splitOuterEquiv`. The equality of
ranges after scalar extension follows from
`SplitPinning.Iso.range_baseChange_negativeBorelHom_comp` in
[PinnedDynamicTransport](../../GroupScheme/Reductive/PinnedDynamicTransport.md).
This supplies the invariance used in descent.
