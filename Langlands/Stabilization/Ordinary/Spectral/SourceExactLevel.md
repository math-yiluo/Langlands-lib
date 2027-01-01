# Prescribing the places in a discrete refinement

The proof of Corollary 5.2 in Arthur, *A stable trace formula III*, §5,
p. 72, allows enlarging the original set of places by one finite place
and multiplying the test by the unramified unit there. The construction
here separates the choice of the enlarged set from any support bound on
individual adelic functions.

For any discrete level `L` and any finite set `V` containing `L.V`,
`DiscreteCoverage.levelAt` gives a refinement with exactly the places
`V`. For each component `componentAt` uses the outside subgroup obtained
from the same finite adelic compact open as at `L`. It is open by
continuity and compact since `V` contains all infinite places. A central
adele trivial on `V` is trivial on `L.V`. Membership in the prescribed
outside level is the same finite adelic condition on this element at
both sets, by `test_outside`. Thus the old component character condition
applies. Splitting follows from `DiscreteCoverage.split` for the global
central torus. The outside subgroup has the required image by
`SphericalLevel.map_outsideLevel`. Outside `V` the previous hyperspecial
and unramified conditions still apply. The level and torus families are
unchanged, proving `refines_levelAt`.

Assume `TensorLevels` with exceptional set `L.V` and compatibility of `L`
with the transfer levels. For any finite place `p` outside `L.V`,
`TensorLevels.auxiliary` applies the construction to the insertion of `p`.
Compatibility follows from `TensorLevels.spherical` and realization from
the archimedean condition. The added unit is good by the choice of `p`.

`auxiliary_mem` places the enlargement of every projected test in the
product span for any `AuxiliaryLevel.Factors` on this refinement. It uses
`Factors.covers` and `TensorLevels.enlarge_mem`. Here the old factors
have full component sets and the excluded rows at the added place must
lie in the level kernel. More generally `Factors.refinement` equips any
such auxiliary level with the tensor refinement of `SourceTensorSpans`
given `ProductDescent` on its realized products. The construction leaves
local identifications and spectral descent as inputs.
