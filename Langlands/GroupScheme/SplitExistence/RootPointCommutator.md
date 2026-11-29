# Integral Chevalley commutator terms on rational points

Module `Langlands.GroupScheme.SplitExistence.RootPointCommutator`.

Let `D` be `ChevalleyLieData` for a finite reduced based root datum and `G`
a `ChevGroup` for `D.toChevalleyData` over a field `k`.
`ChevalleyLieData.rootPt_commutator` gives the commutator of `G.rootPt α s`
and `G.rootPt β t` for every nonopposite pair and all `s, t : k`. It uses
the commutator convention `xyx⁻¹y⁻¹`. For each term of
`(D.commutatorExpansion α β hopp).terms`, the corresponding factor is
`G.rootPt γ (c s^i t^j)`, where `γ = iα + jβ`. The product follows the
order of the integral list. For equal roots the list is empty.

For any assignment `ε : J → ℤˣ`, `ChevGroup.rescaledRootPt` is the point
`G.rootPt γ (ε_γ s)` with the unit cast to `k`. The list
`ChevalleyLieData.rescaledCommutatorTerms` has the same ordered roots and
exponents, with each coefficient `c` replaced by
`ε_γ⁻¹ ε_α^i ε_β^j c` in `ℤ`. The lemmas
`rescaledCommutatorTerms_ordered` and `rescaledCommutatorTerms_same` record
the height order with distinct roots and the empty equal-root case.
`ChevalleyLieData.rescaledRootPt_commutator` gives the point identity for
this list in the rescaled coordinates.

For the raw formula, the proof sends the rational points to invertible
matrices over the global sections of `Spec k`. This map is injective
because the representation inclusion is a monomorphism and
`GeneralLinear.pointsEquiv` is an equivalence. `ChevGroup.pointsEquiv_rootPt`
identifies each image with the divided-power exponential at the
corresponding global section. The universal matrix identity specializes
at the images of `s` and `t` under the inverse of `Scheme.ΓSpecIso`.
For the rescaled formula the proof evaluates the raw formula at
`ε_α s` and `ε_β t`. In every factor the unit of the output coordinate
cancels the inverse unit in the new coefficient. Both arguments apply
in every characteristic and over fields of every size.

The point identity in raw coordinates comes from Robert Steinberg,
*Lectures on Chevalley Groups*, AMS 2016, Chapter 3, Lemma 15 and its
corollary, printed pp. 19–20 (PDF pp. 32–33). The unit formula is obtained
by changing coordinates in that monomial identity.
Literature ID `steinberg-2016-lectures-chevalley-groups`, SHA-256
`e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`.
