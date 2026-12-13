# Finite restricted tensor factorization from single-place isotypy

Theorem II.2.1 of Kazhdan and Patterson describes the exceptional representation \(V_\theta\)
in terms of the local longest-intertwiner images \(V_0(\omega_v)\). This module gives a
conditional proof of `KPThetaFiniteFactorizationStatement`, the assertion that \(V_\theta\)
is isotypic under the restricted product of the covers at the finite places. The input
`KPThetaFiniteComponentStatement` gives isotypy at each finite place. [Kazhdan and Patterson,
*Metaplectic forms*, §II.2, printed p. 118](https://www.numdam.org/item/PMIHES_1984__59__35_0/)

`KPThetaFiniteLocalTypeStatement` supplies three properties of the local images. Each image
is irreducible and every equivariant endomorphism is scalar. At almost every finite place,
any nonzero vector fixed by the lifted level spans all the vectors fixed by that level.
`kpThetaFiniteFactorizationFromLocal` proves the factorization from these local properties
and single-place isotypy. `kpThetaFiniteFactorizationReduction` gives the implication that
also takes `KPExceptionalResidueStatement` as a hypothesis.
`kpThetaFiniteFactorizationProperties_of_local` applies the assembly to a given cover and rank.

Linearity on the Eisenstein section space identifies the span of the residues with
the range of the restricted residue map. Each element of the finite restricted product has
trivial archimedean projection, so `kpExceptionalResidue_rightTranslation_of_infinite_eq_one`
makes that range stable under right translation. The finite level of an inducing section
gives invariance under a full reference tail. Covariance carries this invariance to its
residue. The comparison of the two local covers identifies the single-place right translations
with the corresponding singleton subgroup action.

The proof applies `iSup_range_intertwiningMap_eq_top_of_local_isotypic` to the action on the
residue space. It fills the finitely many missing reference vectors with nonzero vectors
in the irreducible factors and transfers the spanning intertwiners to the specified
restricted tensor product using the surjective map induced by the local identities.
A number field has a finite place because its ring of integers is not a field. Single-place
isotypy at such a place supplies a nonzero vector in the residue space, so among the
spanning intertwiners from the restricted tensor product there is a nonzero one.

`translationOn` is the action on a translation-stable subspace of functions.
`iSup_range_translationOn` and `isRightTranslationIsotypic_of_iSup_range`
pass between the function-space formulation of isotypy and the supremum of
intertwiner ranges in that subspace, with nonvanishing supplied separately
in the reverse direction. `exists_ne_zero_mem_of_isRightTranslationIsotypic`
extracts this nonvanishing from the function-space formulation.
