# One term of a basic trace expansion for the Harris similitude group

Module `Langlands.Representation.RealReductive.Bridge.HarrisUnifiedTermExpansion`.

A basic representation `π_{δ,ν}` of the Harris similitude group with central character `χ⁻¹`
and infinitesimal character `ξ` contributes to a basic trace expansion either finitely many
tempered Harris representations or one basic trace family (Clozel–Delorme 1990, §5.2 and
Théorème 1). This module records, in one statement, everything that the common basic trace
expansion needs from one such term. The content is internal to the Library.

## Results

- `harrisEnvelopingCenterMap_surjective`: the map `harrisEnvelopingCenterMap D C` from the centre
  of `U(D.complexLieAlgebra)` to the centre of the enveloping algebra of the complexified Lie
  algebra of `harrisSimilitude D C` is surjective; the inverse Lie equivalence gives a preimage
  (`envelopingHom_symm_apply`).
- `RealRepresentation.lift_center_eq_of_hasInfinitesimalCharacterOnHarishChandraModule`: a Harris
  representation `P` with a central character, embedded by an intertwining isometry into a
  Hilbert representation `π` of the similitude group whose Harish-Chandra space has
  infinitesimal character `ξ`, has a nonzero finite part on which the centre acts through
  `ξ ∘ harrisEnvelopingCenterMap`. Proof: the representation clause of
  `harrisSimilitudeRepresentationBridge` gives a Harish-Chandra module structure on the finite
  part of `P` matching `P.lie`; `HasSpecifiedInfinitesimalCharacter.of_linearIsometry`
  transfers `ξ` to it, and the results of
  `Langlands.Representation.RealReductive.Bridge.HarrisInfinitesimalCharacterTransfer` conclude.
- `exists_unifiedTermExpansion D C χ μ hS83 hS52 hS84 hS91 hline`: let `(P, δ, ν)` be basic data
  of `harrisSimilitude D C` with central character `χ⁻¹` on `π_{δ,ν}`, whose Harish-Chandra space
  has infinitesimal character `ξ`. Assume `BasicImaginaryTemperedStatement`,
  `InductionBasicStatement`, `BasicCentralCharacterStatement`,
  `InducedTraceHolomorphyStatement` and `BasicLinePolynomialInfinitesimalCharacter` for
  `harrisSimilitude D C`. Then there are finitely many Harris representations `Q k` and basic
  trace families `B k` with points `ν' k` such that:
  1. each `Q k` is tempered for `μ`, has central character `χ⁻¹` and a nonzero finite part, and
     the Harris enveloping centre acts on it through `ξ ∘ harrisEnvelopingCenterMap`;
  2. for each `B k` there are a central element `z`, a coordinate `i` determining the imaginary
     parameter, and a polynomial `p` of positive degree, such that whenever `z` acts on a
     constituent of `B k` at `t` by a scalar `c`, then `c = p(t i)`;
  3. the constituents of each `B k` at every `t` are `K∞`-equivalent to those at `0`;
  4. the multiplicity of every continuous `K`-type in `π_{δ,ν}` is the sum of its multiplicities
     in the `Q k` and in the constituents of the `B k` at `0`;
  5. the trace of `π_{δ,ν}` on a test function is the sum of the traces of the `Q k` and of the
     values `(B k).trace f (ν' k)`.

## Proof of `exists_unifiedTermExpansion`

Apply `exists_basicTermExpansion`.

- In the tempered case, the `Q k` are the constituents. Item 1 is the previous result applied to
  their embeddings into `π_{δ,ν}`; item 4 is
  `finrank_gkIntertwiners_of_harrisOrthogonalEmbeddings`; item 5 is the trace identity of the
  case; there are no families.
- In the family case there are no `Q k` and one family `B` of dimension one, at the point `s`
  with `ν = ν₀ + s α`. `BasicLinePolynomialInfinitesimalCharacter` gives a central element `z₀`
  and a polynomial `p` of positive degree with `ξ_s(z₀) = p(s)` for the infinitesimal character
  `ξ_s` of `π_{δ, ν₀ + s α}`. Take `z` with `harrisEnvelopingCenterMap z = z₀` (surjectivity)
  and the polynomial `p(i X)`, of the same positive degree. A constituent at real `t` embeds into
  `π_{δ, ν₀ + (t i) α}`, so by the previous result `z` acts on it by `ξ_{t i}(z₀) = p(i t)`;
  scalars on its nonzero finite part are unique, which gives item 2. Item 3 is part of
  `exists_basicTermExpansion`. For item 4, the multiplicities of `π_{δ,ν}` equal those of
  `π_{δ,ν₀}` (`ParabolicPair.finrank_gkIntertwiners_normalizedInduction_eq`), which is the
  orthogonal sum of the constituents at `0`
  (`finrank_gkIntertwiners_of_harrisOrthogonalEmbeddings`). Item 5 is the trace of the family
  at `s`.
