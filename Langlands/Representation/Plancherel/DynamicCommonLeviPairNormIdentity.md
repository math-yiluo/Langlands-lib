# The norm identity for a common-Levi pair of opposite parabolics

Let `χ` be a cocharacter of `G` with literal Levi `M(F)`, and let `ψ`, `ψ'`
be cocharacters with the same centralizer whose radicals meet trivially.
This module proves the Hermitian adjunction of the two compact standard
integrals between `P(ψ)` and `P(ψ')`. It then proves the identity
`(J(y) φ, J(y) φ) = s (φ, φ)` at self-dual parameters `y` where the
continued round trip is the scalar `s`. This is the identity behind
Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, proof of IV.3 (6), printed p. 287, and Lemma V.2.2, printed
p. 293 (`waldspurger-2003-plancherel`).

The compact pictures carry the Library's Hermitian pairing
`compactPictureHermitianPairing`, `(φ, φ') = ∫_K b(φ(k), φ'(k)) dk`, for an
invariant positive definite form `b` on the inducing representation `A`. The
pairing is conjugate-linear in the first argument.

## Hermitian adjunction on the convergence domains

`compactFamily_hermitianAdjunction`: assume `U(ψ) ∩ U(ψ') = 1`, that the
restrictions of the modular characters of `U(ψ)` and `U(ψ')` to `M(F)` are
inverse (`hrec`), and that `K` is stable under the two Levi projections. Let
`z` lie in the full convergence domain from `P(ψ)` to `P(ψ')`, and let
`z† = z̄⁻¹` lie in the full domain back. Then

```text
(J_{P(ψ')|P(ψ)}(z) φ, φ') = (φ, J_{P(ψ)|P(ψ')}(z†) φ').
```

The proof instantiates the generic
`OppositeIntertwiningHermitianAdjunction.compactPicture_adjunction` with the
measures of the pair families (`DynamicCommonLeviCompact`), as
`DynamicCommonLeviPairDual.compactFamily_dualAdjunction` does for the duality
pairing. The relation `conj(z(m)) z†(m) = 1` is
`conj_parameterTransport_mul_conjInv`.

## The norm identity after continuation

`continuedOperator_pairing_self`: let `A` be admissible, and let `p`, `q`
continue the compact integrals from `P(ψ)` to `P(ψ')` and back on their full
domains. Let `D` be a nonempty open subset of the forward full domain. Let
`y` satisfy `y† = y`, let `p` and `q` be regular at `y`, and let
`q(y) ∘ p(y) = s · id`. Then for every compact vector `φ`,

```text
(p(y) φ, p(y) φ) = s (φ, φ).
```

On `D` the conjugate inverse lies in the reverse full domain
(`DynamicCommonLeviPairDual.conjInv_mem_pairFullDomainRegion`). So the
adjunction of the first section holds on `D` and extends to all regular
parameters (`continuedOperator_adjoint`). At `y = y†` it gives
`(p(y) φ, p(y) φ) = (φ, q(y) p(y) φ) = s (φ, φ)`.

In the application `y` is a unitary unramified character, for which
`y† = y`, and the scalar `s` comes from generic scalarity of the continued
round trip.
