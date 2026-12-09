# Counting Weyl classes of forms on the compact Cartan subalgebra of \(U(n-1,1)\)

Fix \(\lambda_0\in\mathbb C^n\) (`lam₀`) with pairwise distinct entries. On
the diagonal compact Cartan subalgebra \(\mathfrak t\) = `clozelCartan n` of
\(\mathfrak u(n-1,1)\), this module considers the forms
`cartanForm (lam₀ ∘ π)` for permutations \(\pi\) of \(\{0,\dots,n-1\}\),
that is, the reorderings of the coordinates of \(\lambda_0\). It counts
their classes under Weyl conjugacy (`IsWeylConjugate`) by the right cosets
`HarrisWeylQuotient () hn` of the signature Weyl subgroup
`harrisSignatureWeylSubgroup () hn`, the stabilizer of the last coordinate
\(n-1\). It also determines which of these forms are regular
Harish-Chandra parameters.

## Weyl classes

- `cartanForm_comp_perm_injective`: for injective \(\lambda_0\), distinct
  permutations give distinct forms, since `cartanForm` is injective.
- `isWeylConjugate_cartanForm_comp_iff`: `cartanForm (lam₀ ∘ π)` and
  `cartanForm (lam₀ ∘ π')` are Weyl conjugate if and only if \(\pi^{-1}\)
  and \(\pi'^{-1}\) lie in the same right coset (`QuotientGroup.rightRel`).
  By `isWeylConjugate_cartanForm_iff` (module
  `ClozelNoncompactUnitaryWeyl`), conjugacy means
  \(\lambda_0\circ\pi=\lambda_0\circ\pi'\circ\sigma\) for a permutation
  \(\sigma\) preserving the blocks \(\{k<n-1\}\) and \(\{n-1\}\). By
  injectivity of \(\lambda_0\) this is \(\pi'^{-1}\pi=\sigma\), and
  `mem_harrisSignatureWeylSubgroup_iff` says that such \(\sigma\) are the
  elements of the signature Weyl subgroup.
- `weylClassesEquiv`: let \(P\) be a predicate on forms on \(\mathfrak t\)
  that holds exactly for the forms `cartanForm (lam₀ ∘ π)`. Then the forms
  satisfying \(P\) modulo `IsWeylConjugate` are in bijection with
  `HarrisWeylQuotient () hn`. The class of `cartanForm (lam₀ ∘ π)` goes to
  the coset of \(\pi^{-1}\). The permutation of a form is recovered by
  `Classical.choose`, and the previous item shows that the map is well
  defined and injective. The coset of \(w\) is the image of
  `cartanForm (lam₀ ∘ w⁻¹)`. The theorem `harrisWeylQuotientCard` (module
  `HarrisKottwitzWeylQuotient`) shows that this quotient has \(n\)
  elements.

## Regular Harish-Chandra parameters

- `rhoCoeff_comp`: `rhoCoeff (μ ∘ π) j = rhoCoeff μ (π j)`. The two counts
  defining `rhoCoeff` (module `ClozelNoncompactUnitaryRoots`) are reindexed
  by \(\pi\).
- `rhoCoeff_of_strictAnti`: if the real parts of \(\mu\) strictly decrease,
  `rhoCoeff μ j` \(=\tfrac{n-1}2-j\). There are \(n-1-j\) indices after
  \(j\) and \(j\) indices before it (`Fin.card_Ioi`, `Fin.card_Iio`).
- `isHarishChandraParameter_cartanForm_comp_iff`: suppose the real parts of
  \(\lambda_0\) are pairwise distinct. Then every `cartanForm (lam₀ ∘ π)`
  is regular (`isRegularParameter_cartanForm_iff`). It is a regular
  Harish-Chandra parameter if and only if every
  \(\lambda_{0,j}-\)`rhoCoeff lam₀ j` is an integer, a condition
  independent of \(\pi\). This combines
  `isHarishChandraParameter_cartanForm_iff` (module
  `ClozelNoncompactUnitaryTorus`) with `rhoCoeff_comp`.
