# A basic representation of the Harris similitude group as tempered constituents or as a point of a basic trace family

Module `Langlands.Representation.RealReductive.Bridge.HarrisBasicTermExpansion`.

Each basic representation `π_{δ,ν}` in the character expansion of a Harris representation
contributes to `HarrisCommonBasicTraceExpansionStatement` either tempered representations or a
point of a basic trace family (Clozel–Delorme 1990, §5.2 and Théorème 1). This module makes the
case distinction for the Harris similitude group, whose split parts exceed the central split Lie
algebra by at most one dimension. The content is internal to the Library.

## Result

`exists_basicTermExpansion D C χ μ hS83 hS52 hS84 hS91`, with the general statements
`BasicImaginaryTemperedStatement`, `InductionBasicStatement`, `BasicCentralCharacterStatement`
and `InducedTraceHolomorphyStatement` for `harrisSimilitude D C` as hypotheses: let `(P, δ, ν)`
be basic data and let `π_{δ,ν}` have central character `χ⁻¹`. Then one of the following holds.

1. `π_{δ,ν}` is the orthogonal sum of the images of finitely many intertwining isometric
   embeddings of Harris representations `Q k`, tempered for `μ`, with central character `χ⁻¹`
   and a character of the positive scalars, and the trace of `π_{δ,ν}` on the zero group (for
   the image of `μ`) is the sum of the traces of the `Q k`.
2. There are a basic trace family `B` of dimension one, parameters `ν₀`, `α ≠ 0` with `α`
   vanishing on the central split Lie algebra, and a point `s` with `ν = ν₀ + s α`, such that
   the trace of `B` at `s'` is the trace on `π_{δ, ν₀ + s' α}`, the constituents of `B` at real
   `t` are the summands of orthogonal decompositions of `π_{δ, ν₀ + (t i) α}` by intertwining
   isometric embeddings, and the constituents at every `t` are `K∞`-equivalent to those at `0`.

## Proof

If the space of `π_{δ,ν}` is zero, case 1 holds with no constituents
(`hasTraceOn_zero_of_subsingleton`). Otherwise
`harrisSimilitude_finrank_splitPart_le` and `ParabolicPair.orthogonal_eq_zero_or_line` leave
two cases.

- The vectors of the split part orthogonal to the central split Lie algebra are zero. Then `ν`
  is imaginary on them, and `exists_temperedConstituents` gives case 1.
- They are the multiples of one vector `H₁`, with coordinate functional `u`. Let `α` be `u`
  viewed as a complex parameter and `ν₀ = ν - ν(H₁) α`, so `ν = ν₀ + ν(H₁) α`
  (`ParabolicPair.line_apply_of_orthogonal`). Along the line the central character stays
  `χ⁻¹` (`ParabolicPair.hasCentralCharacter_add`). At `ν₀` the central exponent gives the
  covariance condition `exp ν₀(H) = χ(exp H)⁻¹` (`ParabolicPair.exp_centralSplit_eq`, where
  `splitCharacterOfCenter D C χ` is continuous by `continuous_of_action_eq_smul`). Hence
  covariant traces are entire along the line (`ParabolicPair.exists_lineTrace`), and
  `exists_basicTraceFamily_of_line` gives the family of case 2 with `s = ν(H₁)`.
