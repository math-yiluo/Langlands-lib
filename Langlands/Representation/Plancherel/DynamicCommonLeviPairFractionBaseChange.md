# The round-trip fraction of a common-Levi pair under a twist of the base

This module compares the round-trip fractions of the compact standard
integrals on two inducing representations of a common Levi `M(F)` that differ
by an unramified twist. In Waldspurger, *La formule de Plancherel pour les
groupes p-adiques (d'après Harish-Chandra)*, VI.4.1(ii), printed pp. 312–313
(`waldspurger-2003-plancherel`), the Plancherel density and the intertwining
operators near a point of an orbit are written as functions of the parameter
`λ` of the twist `σ_λ` of one fixed representative `σ`. The result below is
the statement that the round-trip scalar of `σ_λ` at a parameter `y` is the
round-trip scalar of `σ` at the translated parameter.

## Statement

The setting is that of `DynamicCommonLeviCompactBaseChange`. `χ` has literal
Levi `M(F)`. The cocharacters `ψ`, `ψ'` have the centralizer of `χ`, and `K`
is in Iwasawa position for `P(ψ)` and `P(ψ')`. For `A` a representation of
`M(F)`, `J A` is the compact integral from `P(ψ)` to `P(ψ')` on its full
convergence domain `Ω A`, and `J' A` is the integral back on its domain
`Λ A`.

`continuedCompositeRationalScalar_pair_baseChange`: let `e` identify the twist
of `A` by the unramified character `τ` with `B`. Let `p₁`, `p₂` be full-domain
continuations of `J A` and `J' A`, with nonempty open subsets `D₁ ⊆ Ω A` and
`D₂ ⊆ Λ A`. Assume that `p₂ ∘ p₁` is scalar at every common regular parameter
of a nonempty open set `U`. Let `p₁'`, `p₂'` be any full-domain continuations
of `J B` and `J' B`. Let `(v, ℓ)` and `(w, m)` be compact vectors and
functionals on `A` and `B` with `ℓ v = 1` and `m w = 1`. Then the fraction
extracted from `p₂' ∘ p₁'` by `(w, m)` is the translate by `τ` of the fraction
extracted from `p₂ ∘ p₁` by `(v, ℓ)`:

```text
S_B(y) = S_A(τ y).
```

## Proof

This is `continuedCompositeRationalScalar_base_independent` of
`ContinuedIntertwiningScalarBaseChange`. Its carrier equivalences are the
compact base-change equivalences `compactBaseChange` of the pictures of
`P(ψ)` and `P(ψ')` defined by `e`. Its open sets on `B` are the inverse
images of `D₁` and `D₂` under translation by `τ`. These lie in `Ω B` and `Λ B`
by `pairFullDomainRegion_baseChange_iff`. The naturality squares are
`compactFamily_baseChange`, applied once to the forward integral and once,
with `ψ` and `ψ'` exchanged, to the reverse integral.
