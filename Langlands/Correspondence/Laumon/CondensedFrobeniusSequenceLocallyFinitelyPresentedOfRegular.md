# Reduction of the locally finitely presented input to regular modules

`Langlands.Henniart.Laumon.condensedFrobeniusSequenceLocallyFinitelyPresented_of_regular`
proves that
[CondensedFrobeniusSequenceRegularStatement](CondensedFrobeniusSequenceRegular.md)
implies `CondensedFrobeniusSequenceLocallyFinitelyPresentedStatement`.
It applies to a pro-étale locally finitely presented module over the condensed
\(\overline{\mathbf Q}_{\ell}\) on a separated finite-type scheme \(X\) over a finite
field of characteristic different from \(\ell\).

The proof uses local finite type over the field to get `IsLocallyNoetherian X.left`,
and quasi-compactness over the field to get `CompactSpace X.left`. Together they give
`IsNoetherian X.left` and a noetherian underlying space. The pinned
`weil-conjectures` result `isLocallyFree_of_isLocallyFinitelyPresented_of_noetherianSpace`
makes the module pro-étale locally free of finite rank. The theorem
`frobeniusSequence_of_isLocallyFree` then gives its Frobenius property from the property
of regular modules over the members of a free cover.

The coefficient-specific local freeness theorem is in
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.LocallyFreeOfFinitelyPresentedField`
at `a25955cde4f85f67bef3149a6efc3efe20c22132`. The remaining step is the
coefficient-independent [locality argument](CondensedFrobeniusSequenceLocal.md).
