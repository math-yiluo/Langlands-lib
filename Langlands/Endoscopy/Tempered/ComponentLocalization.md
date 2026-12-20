# Identifying the indices of a restricted comparison with global components

Module: `Langlands.Endoscopy.Tempered.ComponentLocalization`.

## Mathematical content

A restricted comparison `D : RestrictedComparison X F` (module
`Langlands.Endoscopy.Tempered.RestrictedComparisonStatement`) has an abstract finite
index set `X`, abstract tests `D.Z`, and two families of terms
`D.operatorTerm`, `D.endoscopicTerm : X → D.Z → ℂ`. Its property `D.Summed` is

`∀ z ∈ D.Z, ∑_{x ∈ X} (D.endoscopicTerm x z − D.operatorTerm x z) = 0`.

In Arthur, *The endoscopic classification of representations: orthogonal and
symplectic groups*, §6.4, the identity (6.4.2) has exactly this shape: the index `x`
runs over local components, `x ↦ ẋ` is the isomorphism onto the corresponding global
components of the global pair `(Ġ, φ̇)`, and the two terms are the global linear
forms `ḟ'_Ġ(φ̇, ẋ)` and `ḟ_Ġ(φ̇, ẋ)` evaluated on a global test function `ḟ`. Mok,
*Endoscopic classification of representations of quasi-split unitary groups*,
Proposition 7.4.1 ((7.4.5), (7.4.6)) has the same shape.

`ComponentTerms.Localization C T D`, for component-indexed terms `C` of a global pair
(module `Langlands.Endoscopy.Tempered.ComponentSum`) and a set `T` of its components,
consists of

- a bijection `comp : X ≃ T` (the map `x ↦ ẋ` onto `T`);
- a map `test : D.Z → C.H` (the global test function attached to a test of `D`);
- the equalities `D.operatorTerm i w = C.op (comp i) (test w)` and
  `D.endoscopicTerm i w = C.endo (comp i) (test w)`.

The endoscopic term is compared with `f'_G(ψ, ẋ)`, not `f'_G(ψ, s_ψ ẋ)`: this is the
form of (6.4.2) for generic parameters, where `s_ψ = 1`.

## The conclusion on a set of components

`ComponentTerms.SummedOn C T` is the conjunction of

1. `∀ f, C.signedSum T f = 0`: the signed sum
   `∑_{x ∈ T} ε^G_ψ(x) (f'_G(ψ, s_ψ x) − f_G(ψ, x))` vanishes on every global test
   function;
2. if `C` is generic (`s_ψ = 1`, `ε^G_ψ = 1`), then
   `∀ f, ∑_{x ∈ T} (f'_G(ψ, x) − f_G(ψ, x)) = 0`, the form of Arthur (6.4.2) with the
   endoscopic term first;
3. if `C` is generic, every restricted comparison `D : RestrictedComparison X F` (with
   `X` finite) that has a localization `C.Localization T D` satisfies `D.Summed`.

Its universe parameters, in order, are `uS uH` (those of `C`) followed by
`uX uF uT uI uP uK uA uZ` (those of `X`, `F` and the remaining universes of
`RestrictedComparison`), so that item 3 quantifies over restricted comparisons in
fixed universes.

## Lemmas

`ComponentTerms.Localization.summed`: if `C` is generic and the signed sum
`C.signedSum T g` vanishes for every global test function `g`, then `D.Summed` holds
for every localization of `D` at `T`.

Proof: for a test `w`, `ComponentTerms.sum_sub_eq_signedSum` rewrites
`∑_i (D.endoscopicTerm i w − D.operatorTerm i w)` as `C.signedSum T (test w)`, which
vanishes by hypothesis.

`ComponentTerms.summedOn_of_vanishing`: if `C.signedSum T f = 0` for every `f`, then
`SummedOn C T`. Item 2 follows by `ComponentTerms.signedSum_of_generic`, item 3 by
`Localization.summed`.

## Sources

- J. Arthur, *The Endoscopic Classification of Representations. Orthogonal and
  Symplectic Groups*, AMS Colloquium Publications 61, 2013, §6.4, (6.4.2).
- C. P. Mok, *Endoscopic classification of representations of quasi-split unitary
  groups*, arXiv:1206.0882v5, Proposition 7.4.1.
