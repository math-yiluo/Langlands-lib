# Generic components in the finite completion used by the cover

`Langlands.KazhdanPatterson.KPCuspidalGenericComponentStatement` specializes local genericity of cuspidal representations to the component convention in `KPGlobalLiftStatement`.

Let $S$ realize a cuspidal representation of $\mathrm{GL}_{r'+1}$ over a number field $K$ with compact adele quotient. Assume the split centre acts trivially. At any finite place $v$, fix a bicontinuous field isomorphism from `FiniteCompletion K v` to the completion for `HeightOneSpectrum.adicAbv K v`. There exists a representation $\pi$ over the latter field, generic for a unitary additive character in the sense of `Whittaker.IsGeneric`. In particular it is irreducible and admissible. Its pullback along the entrywise field isomorphism has a nonzero intertwiner into the local restriction of $S$, and the images of all such intertwiners span that restriction.

This is an internal formulation of the combination of `CuspidalSplitCentreUnitaryCentralCharacterStatement`, local genericity at the finite completion and the isotypy of a presented local component. It does not impose a central character condition on individual inducing blocks or assert the existence of a lift to the cover.
