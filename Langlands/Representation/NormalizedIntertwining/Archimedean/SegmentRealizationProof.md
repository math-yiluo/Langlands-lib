# The archimedean segment realization

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentRealizationProof`,
namespace `Langlands.NormalizedIntertwining.Archimedean`.

## Main result

```lean
theorem segmentRealization : SegmentRealizationStatement
```

`SegmentRealizationStatement` (module `SegmentDiagramInputs`) is the conjunction of
`SegmentRealizationFor ℝ realParameterSystem` and `SegmentRealizationFor ℂ
complexParameterSystem`. For `F = ℝ` and `F = ℂ`, let `π_i` (`i < m`) be irreducible
admissible blocks of `GL_{n_i + 1}(F)`, `b_i = k_i / 2`, and let each `J_i` be isomorphic to the
image of a normalized value `N(w_i, π_i[b_i] ⊗ ⋯ ⊗ π_i[-b_i], 0)` of the reversal of segment
`i`. Then for every permutation `w'`, the normalized operator `N(w, w'π', w'λ'(t))` of the
reversal `w` inside segments, as a family in `t ∈ ℂᵐ`, is holomorphic at every `t`, and there
are injective `(𝔤, K)`-maps `E(t) : I(J, t) → I(ww'π', ww'λ'(t))`, given by one linear map on
the compact charts, whose range is the range of every value of that operator at `t`. This is
the archimedean case of Mœglin–Waldspurger (1989), §I.11, pp. 640–641, with the normalized
operators of §I.1, p. 607, and the factorization inside segments of §I.8, p. 633.

## Proof

The proof is the one-line application

```lean
segmentRealizationReduction Langlands.Archimedean.realLanglandsQuotientUnique.{0}
```

- `segmentRealizationReduction` (module `SegmentRealizationReductionProof`) proves
  `SegmentRealizationReductionStatement`, the implication
  `RealLanglandsQuotientUniqueStatement.{0} → SegmentRealizationStatement`. Its paired page
  describes the construction of the maps `E(t)`, their compact chart, the holomorphy along the
  segment parameters and the identification of the image. The complex half holds without the
  premise; the premise supplies, over `ℝ`, that two real Langlands parameters of the same
  irreducible admissible block are permutations of each other.
- `Langlands.Archimedean.realLanglandsQuotientUnique` (module
  `Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueProof`) proves
  `RealLanglandsQuotientUniqueStatement` in every carrier universe; it is used at universe `0`.
  This is the uniqueness of the ordered data of a real Langlands quotient, Knapp (1994),
  Theorem 1(a), (c), p. 400.

The theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
