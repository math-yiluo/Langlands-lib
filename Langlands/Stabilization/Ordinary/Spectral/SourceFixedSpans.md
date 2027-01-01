# One spherical refinement per infinitesimal character

In the proof of Corollary 5.2 of *A stable trace formula III*, §5,
pp. 71–73, Arthur uses products on a fixed set of places and allows an
extra unramified place with its unit. This module derives sufficient
conditions for the two spans of `FiniteSpans` using a single refinement
for each infinitesimal character. The refinement can depend on the
character but works for every projected test at the original level.

Let `L` be compatible with the transfer levels and suppose `TensorLevels`
holds with exceptional set `L.V`. In particular the infinite compact
conditions hold, and the integrality and good unit conditions hold away
from `L.V`. The result also applies when the exceptional set is smaller,
by `TensorLevels.mono` from `SourceAuxiliaryLevel`.

* `TensorLevels.spherical` uses `OutsideFits.of_enlarges` on each
  component. Every refinement preserving the level and torus data then
  has compatible outside subgroups and good units at the new places.
* `TensorLevels.enlarge_mem` represents any projected test by a tensor at
  `L.V` using `atLevel_surjective`. The adelic transition identity gives
  the same adelic function after insertion of units. `Covers.enlarge_mem`
  now places the enlarged test in the product span. The finite maps need
  only hit the units at the new places and must be onto at the old ones.
* `TensorRefinement.differenceSpan_eq_top` uses this inclusion and
  `ProductDescent.mem_differenceSpan` for a refinement equipped with
  product descent and finite transport for the restricted difference tests.

For the quasisplit case, `TensorRefinement.StableEnlargement` requires a
geometric enlargement of the original model with coefficient families,
the spherical unit in the added test space and regular orbital products.
Its test space must contain the realized Hecke space. `geometric_mem`
then gives an enlarged projected model. The remaining requirements are
`Fibres` for the enlarged products and finite transport on the restricted
unstable tests there.

Assume also that the original stably null space is the regular stable
kernel. `StableEnlargement.unstable_le` extracts the regular normalization
from `Fibres` and applies `SphericalRefinement.extendsRows`. Thus the
enlargement of each unstable test is unstable, and its product span
membership gives the desired inclusion by `ProductDescent.mem_stableSpan`.
`Radii.spansUnstable_of_fixed` applies this at every parameter of the
given height. These criteria leave the descent, transport and indicated
geometric inputs explicit and do not establish the spectral identities.
