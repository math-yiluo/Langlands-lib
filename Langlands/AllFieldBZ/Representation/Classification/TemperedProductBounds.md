# Weak Jacquet bounds under normalized products

`weakJacquetBounds_normalizedProduct` proves that the normalized product
of admissible representations satisfying `WeakJacquetBounds` satisfies
those same bounds in positive total rank. The field is an arbitrary
nonarchimedean local field. The field and representation spaces lie in
universe zero. No irreducibility hypothesis is needed.

The argument adapts the geometric filtration and central scalar calculations
of `Langlands.Representation.Classification.InductionWeakJacquetBoundsAssembly`
and `InductionWeakJacquetBoundsSpectral` to `LocalFieldPackage`. For block
shapes $B$ of induction and $C$ of Jacquet restriction, the normalized
geometric lemma `Langlands.AllFieldBZ.Geometric.padicGeometricLemma` gives
a filtration. A generalized eigencharacter of the block scalars of $C$
occurs in some graded piece. Transport it through the isomorphism identifying
that piece with the functor for a minimal representative $w$.

`isGeneralizedEigencharacter_of_geometricPiece` traces the character back
through refined induction, conjugation, and changes of subgroup by equality.
Indeed, the block scalars of $C$ have constant scalar coordinates on each
inner refinement and hence trivial inner half modulus. Thus the spectrum
after refined induction is detected on the inducing module by evaluation.
The intersection conjugation formula identifies the resulting scalar map
on the source refined Jacquet module with `flattenedBlockScalar` composed
with `chamberRestriction`.

`norm_le_one_of_productPiece` now uses `localFieldRefinedJacquetTensor`.
For the source refinement $S$ the refined Jacquet module is equivalent,
under the product coordinates on its Levi, to the external tensor of the
normalized Jacquet modules for the shapes $S_j$ in the individual factors.
These are admissible by normalized Jacquet admissibility and the identity
with the inverse-half twist of coinvariants. The comparison intertwiner
is injective, so a nonzero generalized-character vector transfers to this
tensor. In the $j$th slot the scalar tuple is the chamber restriction read
at the flattened indices $(j,i)$. The minimal representative preserves the
order inside each source block, so `monotone_chamberIndex` sends the global
chamber condition to the one needed in each slot.
`norm_le_one_of_external_exponent` therefore applies the individual weak
bounds to prove the required inequality in the graded piece.
