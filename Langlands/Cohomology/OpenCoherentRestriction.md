# Coherent modules on open subspaces

`isCoherent_openRestriction` transports the coherence criterion of
[Stacks Project, Tag 01BV](https://stacks.math.columbia.edu/tag/01BV) to an open
subspace. For an open of the subspace, the equivalence of slice sites is the
composite of the restriction equivalence on opens and the equivalence from an
iterated slice to a single slice. The finite-type and kernel conditions pass
along the induced equivalences of module categories.

`isCoherent_open_free_kernel` applies restriction to the given module and to
the structure ring. The finite free module is a finite coproduct of copies of
the restricted structure ring. Its map to the restricted module has a coherent
kernel by [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY).
