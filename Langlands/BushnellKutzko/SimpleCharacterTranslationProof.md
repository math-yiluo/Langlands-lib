# The Translation Principle

`simpleCharacterTranslation` proves `SimpleCharacterTranslationStatement`, the
Translation Principle of Bushnell and Kutzko, *Simple types in GL(N):
computing conjugacy classes* (1994), (2.11), printed p. 123 (PDF p. 136). Let
`[𝔄,n,m+1,γ₁]` and `[𝔄,n,m+1,γ₂]` be simple strata with the same depth-`(m+1)`
character pairs, and let `[𝔄,n,m,β₁]` be simple with `β₁ − γ₁ ∈ 𝔓^{−(m+1)}`.
Then there is a simple `[𝔄,n,m,β₂]` with `β₂ − γ₂ ∈ 𝔓^{−(m+1)}` and the same
depth-`m` character pairs as `[𝔄,n,m,β₁]`.

The module also records two intermediate theorems:

- `simpleCharacterResidueComparison` proves
  `SimpleCharacterResidueComparisonStatement`, BK94 Lemma (5.2) together with
  the equality `𝔅₁ + 𝔓 = 𝔅₂ + 𝔓`;
- `simpleCharacterCriticalTranslation` proves
  `SimpleCharacterCriticalTranslationStatement`, the conclusion of
  BK94 (5.3)–(5.6).

## Proof

The three theorems are obtained by applying three implications that the Library
proves to theorems that the Library proves. The module contains no further
argument.

1. **Residue comparison.** `simpleCharacterResidueComparisonReduction` is
   applied to `pureStratumSimpleApproximation` (BK93 (2.4.1)(i)),
   `simpleCharacterRestrictionTheorem` (BK93 (3.2.4)–(3.2.5), (3.3.18),
   (3.3.21)) and `simpleCharacterIntertwining` (BK93 (3.3.2), (3.3.17)). For
   simple strata `[𝔄,n,0,γ₁]`, `[𝔄,n,0,γ₂]` with the same depth-zero pairs, the
   reduction takes a common simple character, compares the two descriptions
   `J¹_i B_{γ_i}^× J¹_i` of its intertwining, and obtains
   `𝔔₁^t + 𝔓^{t+1} = 𝔔₂^t + 𝔓^{t+1}` for all `t` (BK94 (5.8)). From this it
   derives the comparison of residue fields, prime elements and tame
   corestrictions.
   [Residue comparison reduction](SimpleCharacterResidueComparisonReduction.md)
2. **Critical translation.** `simpleCharacterCriticalTranslationReduction` is
   applied to step 1, to `simpleCharacterLowering` (BK93 (3.5.9)) and to
   `nonsplitFundamentalSimple` (BK93 (2.4.13)). This treats the case
   `k₀(β₁,𝔄) = −(m+1)`. The reduction lowers the comparison of `γ₁` and `γ₂`
   to depth zero, applies step 1, and shows that the derived stratum of the
   perturbation over `F[γ₂]` is nonsplit fundamental with semisimple residue
   centralizer. It is then equivalent to a simple stratum, and refinement
   gives `β₂`.
   [Critical translation reduction](SimpleCharacterCriticalTranslationReduction.md)
3. **Translation.** `simpleCharacterTranslationReduction` is applied to step 2,
   to `simpleCharacterLowering`, `simpleCharacterRestrictionTheorem`,
   `simpleCharacterChoice` (BK93 (3.3.20)) and
   `pureStratumSimpleApproximation`. If `k₀(β₁,𝔄) < −(m+1)`, the stratum
   `[𝔄,n,m+1,β₁]` is simple and the lowering theorem gives `β₂` directly. If
   `k₀(β₁,𝔄) = −(m+1)`, step 2 gives `β₂`, and the twist formula of
   BK93 (3.3.18) identifies the depth-`m` pairs.
   [Translation reduction](SimpleCharacterTranslationReduction.md)

## Sources

Bushnell and Kutzko, *Simple types in GL(N): computing conjugacy classes*
(1994), (2.11), printed p. 123 (PDF p. 136), and §5, printed pp. 132–135
(PDF pp. 145–148), literature ID
`bushnell-kutzko-1994-simple-types-conjugacy-classes`, SHA-256
`fd2077476192d9db15188feea9ff73774fe96296a2a31412d612f2081581efaa`. The route
differs from §5 in two places, described in the pages of the reductions: the
residue comparison is obtained for every hereditary order from BK93 (3.3.2),
with no reduction to a maximal order, and the residue centralizers of the two
derived strata are compared directly in `𝔄/𝔓`.

Bushnell and Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993), (2.4.1)(i), (2.4.13), (3.3.2), (3.3.18), (3.3.20) and (3.5.9), printed
pp. 65, 75, 105, 112, 113 and 121, literature ID
`bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`.
