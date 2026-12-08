# Proof of the intertwining expansion of the regularized weak inner integral

The theorem `commonLeviRegularizedWeakIntertwiningExpansion` proves
`CommonLeviRegularizedWeakIntertwiningExpansionStatement C hindex Q hK hPK ρ hi`
(module `RationalSemistandardWavePacketWeakIntertwiningExpansion`), with the
statement module's variables in the same order and the independent universes
`u` and `uV`.

## What is proved

This is Waldspurger's equations (6), (7) and (9) in the proof of VI.4.1(ii), in
the common-Levi case. Assume the hypotheses of the statement: a generic
cocharacter, a closed matrix embedding, a special vertex compact, source compact
compatibility, the Levi quotient Haar normalization, Schwartz membership of the
component packets, a unit `τ` with `τⁿ → 0`, a component `t`, an index `q` with
the same Levi, matching Levi normalization, lifts of the Weyl conjugacy classes,
an opposite Iwasawa factorization, a section `v` and a Levi point `m`. Then for
almost every orbit point `ω` and every `ε > 0`,
`commonLeviRegularizedWeakInner C Q hK τ t q hFactor ε v m ω` equals the finite
Weyl sum of `componentDensity … ω * commonLeviRegularizedWeakIntertwiningTerm C hi (lift w) v m ω ε`.

## Proof

The proof is one application of three theorems of the Library.

- `commonLeviRegularizedWeakIntertwiningReduction` (module
  `RationalSemistandardWavePacketWeakIntertwiningReductionProof`) proves
  `CommonLeviRegularizedWeakIntertwiningReductionStatement C hindex Q hK hPK ρ hi`.
  This statement says that the pointwise Weyl expansion (6) and the convergence
  statement IV.2.1 together imply the target. Its proof integrates the expansion
  (6) over the radical of `q`, term by term, and evaluates each term by the
  one-summand integral (9).
- `commonLeviWeakTermIntertwiningExpansion` (module
  `RationalSemistandardWavePacketWeakIntertwiningExpansionProof`) proves
  `CommonLeviWeakTermIntertwiningExpansionStatement C hindex Q hK hPK ρ hi`.
  This is equation (6) without the Plancherel density. For almost every orbit
  point `ω` and every `u` in the radical of `q`, the weak term
  `commonLeviWeakTerm` is the finite Weyl sum of the summands
  `commonLeviWeakIntertwiningSummand`. Its proof uses Waldspurger's Proposition
  V.1.1 at regular representatives.
- `commonLeviRegularizedFullDomain` (module
  `RationalSemistandardWavePacketWeakIntertwiningFullDomainProof`) proves
  `CommonLeviRegularizedFullDomainStatement C`. For every `ε > 0`, the
  regularized parameter lies in the region where the standard intertwining
  integral converges absolutely (Waldspurger, Proposition IV.2.1, for unitary
  square integrable data).

The theorem applies the first to the other two.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003): Proposition IV.2.1
(printed p. 284), Proposition V.1.1 (printed p. 289), and the proof of
VI.4.1(ii), equations (6) and (7) (printed p. 310) and (9) (printed p. 312).
