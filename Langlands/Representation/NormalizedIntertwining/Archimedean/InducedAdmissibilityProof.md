# Admissibility of archimedean normalized induction

`inducedAdmissibility` proves `InducedAdmissibility` over both \(\mathbb R\) and \(\mathbb C\). The module also proves the field-generic lemma `isAdmissibleGKModule_inducedRep` for the normalized compact-finite function model.

Fix a continuous finite-dimensional matrix representation of the ambient compact group. For every intertwiner from this representation into the induction, take the Levi slice of its output at the compact identity. The partial evaluations of these slices in a given block variable are compact-finite vectors by `slice_partial_mem_KFinite`. The inclusion of the corresponding block compact group in the ambient compact group makes the partial evaluation equivariant. Indeed, the inducing character is trivial on the compact Levi, so the two translations give the same evaluations of an induced function.

For each source basis vector, `finiteDimensional_span_range_of_compactCoordinates` bounds the span of those partial evaluations over all intertwiners and all fixed values of the other coordinates. The sum over the source basis gives one finite-dimensional space per block. The interpolation lemma `RealLeviProducts.mem_prodSpan` puts every Levi slice at the compact identity in the span of products of these spaces. Products of block basis vectors span this space, so it is finite dimensional.

The linear map taking an intertwiner to the slice at the compact identity is injective. Equivariance recovers all compact slices from the identity slice by acting on the source, and `compactRestriction_injective` recovers the induced vector from its compact restriction. The target of this linear map is finite dimensional, since both the source representation and the space of Levi slices are finite dimensional.

Normalized induction preserves admissibility by compact Frobenius reciprocity in Wallach, *Real Reductive Groups I* (1988), §§5.2.1–5.2.2, pp. 140–141. The proof here uses the blockwise partial evaluations of the function model to obtain the requisite finite-dimensional bound directly.

The field-generic compact-chart bound `inducedRep_isAdmissibleGKModule` is available in `CompactFamilyRange`. The module `InducedAdmissibility` packages admissibility over the real and complex fields.
