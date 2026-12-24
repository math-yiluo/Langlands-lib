# Nonvanishing of root brackets on a split chart: statement

Module `Langlands.Endoscopy.Weighted.FacetSplitBracketNonzeroStatement`.

It states `Langlands.Endoscopy.Weighted.Facet.SplitBracketNonzeroStatement`. Let `D` be a
based root datum, `R` a set of its root indices, `k` a field and `S : SplitChart R k` a split
chart (module `Langlands.Endoscopy.Weighted.FacetSplitChart`). Write `kbar` for the algebraic
closure of `k`, `𝔤` for the Lie algebra `Additive (lieKernel (extG S.G) kbar)` of the base
change of `S.G` to `kbar`, with the bracket of `Langlands.GroupScheme.Lie.FieldLie`, and
`X_a = S.raw a ∈ 𝔤` for the root vector of `a ∈ R`. For `a ∈ R` let `H_a ∈ 𝔤` be the toral
vector whose chart coordinates are `χ ↦ ⟨χ, a^∨⟩`, that is, the preimage under
`Lie.kernelBaseChangeLinearEquiv` of `S.expand (X, 0)` with
`X = (Algebra.linearMap ℤ kbar) ∘ ⟨·, a^∨⟩`.

Assume

1. `5 ≤ ringChar k`;
2. for all `a, b ∈ R` whose roots satisfy `b = -a` in `D.X`, there is `κ ∈ kbar` with
   `κ ≠ 0` and `⁅X_a, X_b⁆ = κ • H_a`.

Then for all `a, b, d ∈ R` whose roots satisfy `d = a + b` in `D.X`,

`⁅X_a, X_b⁆ ≠ 0`.

Here `⟨·,·⟩` is the root pairing `D.datum.toLinearMap` of `D`, `a^∨` is the coroot
`D.datum.coroot a`, and the roots of `a, b, d` are `D.datum.root a` and so on. All the data
are bound inside the proposition: the universes `i x y` of the based datum and `r` of `k`
are its universe parameters, `D`, `R` and `k` are implicit binders, the field structure on
`k` is an instance binder, and `a, b, d` are implicit binders determined by the root
relation.

## Meaning

The hypothesis on opposite pairs says that `X_a, X_{-a}` and `H_a` span a copy of
`𝔰𝔩₂` up to the scalar `κ`. The conclusion is the nonvanishing of the structure constants
`N_{a,b}` of the split Lie algebra for every pair of roots whose sum is a root. The
condition `5 ≤ ringChar k` excludes the characteristics `2` and `3`, where such structure
constants can vanish; the characteristic `0` case is not covered by this proposition, since
then `ringChar k = 0`.

Origin: for a Chevalley basis of a split semisimple Lie algebra, Chevalley's theorem gives
`[x_a, x_b] = ±(r + 1) x_{a+b}`, where `r` is the largest integer with `b - r a` a root
(J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts
in Mathematics 9, Springer, 1972, §25.2, Theorem). Since `r ≤ 2`, the constant `r + 1` is
not divisible by a prime `p ≥ 5`. The statement is the form of this fact that the Library's
split chart data need in the comparison of the tame inertia action with the root datum, in
J. Fintzen, *On the Moy–Prasad filtration*, J. Eur. Math. Soc. 23 (2021), Theorem 4.1.1.
It is an intermediate statement of the Library, phrased with the chart data, and does not
appear verbatim in either source. This file states the proposition and does not prove it.
