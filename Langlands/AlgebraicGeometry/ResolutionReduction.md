# Reduction of resolution of singularities to integral schemes

`SmoothLocusResolution.ofNonemptyAffineOpens` assembles a resolution from
smooth-locus resolutions of the nonempty affine opens of a scheme locally of
finite presentation over a field. It assumes that their maps to the affine opens
form pullback squares under inclusion. The identity map resolves the empty open.
A pullback over an empty open is empty and is therefore isomorphic to the
empty model by initiality. All the models are reduced because their stalks are
domains by smoothness over the field. Thus the compatible affine resolutions
glue by `SmoothLocusResolution.ofAffineOpens`.

`resolutionOfSingularities_of_integral` takes the existence of smooth-locus
resolutions for integral schemes of finite type over `ℂ` as a hypothesis.
Stalks on the smooth locus are domains, so `SmoothLocusResolution.ofIntegral`
combines resolutions of the reduced irreducible components meeting that locus.
The resulting resolution gives the proper map over `ℂ`. Restriction to every
smooth open and density of the inverse image of each dense smooth open follow
from `SmoothLocusResolution.resolutionClauses`.
