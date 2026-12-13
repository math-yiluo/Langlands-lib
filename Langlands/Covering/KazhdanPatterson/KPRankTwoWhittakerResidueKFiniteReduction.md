# Rank-two Whittaker residue from compact-finite continuation

`KPRankTwoWhittakerResidueKFiniteReduction` gives a sufficient set of hypotheses for Theorem II.3.1 of Kazhdan and Patterson, *Metaplectic forms*, pp. 130–131. Its four hypotheses are the archimedean compact-finite forms of Eisenstein continuation, finite Whittaker continuation, exceptional residue and finite component isotypy.

`kpRankTwoWhittakerResidue_of_kFiniteContinuation` chooses the inducing exponent, completed root functions and continued Eisenstein series. It identifies the restricted set of sections with the compact-finite submodule and uses linearity of the exceptional residue there. Finite adelic translations preserve this submodule. The product identity comes from `kpRankTwoEisensteinWhittakerProductStatement` in `KPRankTwoProductProof`. Nonvanishing of a complex Jacquet integral in the dominant chamber supplies the auxiliary sections in the residue formula. The formula expresses the finite residue as a constant times the Whittaker coefficient of an archimedean translate of a residue form.

The local vanishing argument gives support directly from the analytic residue. To prove equivariance, `kpRankTwoWhittakerResidue_of_component_or_factorization` treats the case of a zero residue form separately. Its Whittaker coefficient vanishes, so all bounds can be set to one. In the nonzero case the span of the residues is isotypic at every finite place. The finite component hypothesis gives this directly. Alternatively, given local factorization, `isRightTranslationIsotypic_of_factorization` applies with the chosen section as a witness to nonvanishing. The linearity and finite translation properties established for the residue supply the other hypotheses of that lemma.

The translated span retains its finite-place isotypy because the chosen archimedean element commutes with every finite local image. Translation preserves continuity, rational invariance, genuineness and finite level. Commutation also transfers the prescribed good-place invariance, so the power-center equivariance theorem applies to the translated coefficient. Combining its formula with support proves the claimed implication.

`kpRankTwoWhittakerResidue_of_rankTwoInputs` makes explicit the scope of the last
two inputs used together. For each rank-two cover at parameter zero with its complex
splittings, it suffices to have compact-finite Whittaker continuation and either
finite component isotypy or local factorization for that cover. The implication from
all ranks follows by specialization.
