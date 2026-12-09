# Irreducible relative induction and its block factors

Let \(B\) be a nonempty block shape of positive rank, let \(S\) refine its
blocks, and let \(C=B.\mathrm{flatten}(S)\). Fix a family of covers with the
Kazhdan–Patterson torus law over a nonarchimedean local field, with \(n\)
nonzero in the field and the skew Hilbert pairing having radical the \(n\)-th
powers. Use a faithful coefficient character, local split topologies and
comparison maps with cochain one. The fine Levi carries a genuine
metaplectic tensor product \(\tau_B\) of irreducible factors. Each block
refinement carries a genuine metaplectic tensor product \(\tau_{S,i}\) of
the corresponding factors. Assume `RefinedPowerCentralCompatible` for these
products and their ambient central characters.

`HasIrreducibleNormalizedBlockInductions` asserts that each member of a
given family \(\tau_{S,i}\) of genuine representations of the refined block
Levis induces irreducibly to the cover of its block. Under the hypotheses
above, `isIrreducible_blockInduction_of_refinedInduction` proves this property
when the relative normalized induction \(R\) of \(\tau_B\) to the covered
coarse Levi is irreducible.

This is a derived consequence of the Library's Clifford restriction
and power equivalences. The proof compares the self-intertwining spaces in
`exists_piRepresentation_equiv_metaplecticTensor_comp` and
`refinedInduction_piEquiv_blockInduction_of_piEquiv`. The fine tensor and the
relative induction have scalar endomorphisms by countable-dimensional
Schur's lemma. Their twist invariance gives the centre-power indices as
the dimensions of the restricted endomorphism spaces, and
`index_sup_range_fineLeviPowerMap_eq` identifies those indices. Pullback by
the surjective power presentations preserves both dimensions. The two
equivalences have the same positive multiplicities on their respective sides,
so the restricted external products of the block tensors and of their
normalized inductions have equal endomorphism dimensions.

By `finiteDimensional_finrank_end_refinedExternal_eq` and
`index_sup_blockCoverPowerSubgroup_eq`, this common dimension is the
centre-power index of the product of the full block covers. The centre
acts on the external product of the block inductions through the product
of their central characters, since normalized induction preserves these
characters. Twist invariance and
`Clifford.nonempty_restriction_intertwiningMap_equiv` identify its
restricted endomorphism space with that many copies of its unrestricted
endomorphism space. Projection to one copy gives finite dimensionality,
and comparing dimensions gives unrestricted endomorphism dimension one.

Clifford restriction gives semisimplicity of \(R\) on the power subgroup.
The induced power equivalence and projection to one copy transfer
semisimplicity to the power restriction of the external product. Averaging
over the finite quotient extends semisimplicity to the full product of the
block covers. Semisimplicity and the computed endomorphism dimension give
irreducibility. A nonzero proper subrepresentation of any block induction
would yield a nonzero proper subrepresentation of that external product by
the external-slot construction.
