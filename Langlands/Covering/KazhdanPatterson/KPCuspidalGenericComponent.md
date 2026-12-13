# Genericity of an actual finite component

`Langlands.KazhdanPatterson.kpCuspidalGenericComponent` proves `KPCuspidalGenericComponentStatement`.

Choose an irreducible admissible finite slice by `cuspidalIrreducibleAdmissibleFiniteSliceExistence` and its spectral presentation by `exists_presentation_of_finiteSlice`. At the chosen place $v$, the resulting local representation is irreducible and admissible. Triviality on the split centre gives a unitary central character by `cuspidalSplitCentreUnitaryCentralCharacter`, so `CuspidalSpectralPresentation.exists_generic_at_completion` gives genericity for some unitary additive character of `FiniteCompletion`.

As in the rank two component argument in `KPRankTwoMeticComponentRefinement`, pull this representation back along the inverse of the given field isomorphism, applied entrywise to matrices. `TraceFormula.isGeneric_of_ringEquiv` transports the Whittaker condition and pulls back the additive character. Restricting back along the forward map recovers the original action, since the two matrix maps compose to the identity.

The local subspace inclusion is a nonzero intertwiner because it is injective and the local component contains a nonzero vector. Finally `CuspidalSpectralPresentation.localComponent_isotypicPart_eq_top` supplies the spanning assertion.
