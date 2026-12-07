# The inputs of the generic segment diagram (MW §I.11)

The module `Langlands.Representation.NormalizedIntertwining.GenericSegmentDiagramInputsProof`
proves `genericSegmentDiagramInputs`: `NormalizedCocycleStatement`,
`TemperedHolomorphyStatement` and `SquareIntegrableSegmentDiagramStatement` imply
`GenericSegmentDiagramInputsStatement` (module `GenericSegmentDiagramReduction`). With
`genericSegmentDiagram_of_inputs` this gives `genericSegmentDiagram_of_squareIntegrable`:
the same three statements imply `GenericSegmentDiagramStatement`, the Proposition of Mœglin
and Waldspurger, *Le spectre résiduel de GL(n)* (Ann. Sci. ÉNS 22, 1989), §I.11, printed
pp. 640–643. `RefinedIntertwiningAtPointStatement` enters through the Library theorem
`refinedIntertwiningAtPoint`. The module assembles results of the modules
`GenericSegmentRangeEquality`, `SegmentDiagramFourthHolomorphy`,
`SegmentDiagramReversalInputs` and `SegmentDiagramRegularLocus`. The arrangement is derived.

Throughout, `π'` is the segment list `w'⁻¹(π_1, …, π_1, …, π_m, …, π_m)`, `λ'(t) = w'⁻¹ λ(t)`
(`segmentParameter`), and `w` reverses every segment.

## Presentations with literal sizes

- `exists_literalRefinement`: the presentations `π_i ≅ δ_{i,1}[v_{i,1}] × ⋯` on arbitrary
  shapes `C_i` can be taken on the shapes `literalRefinementShape n len n' hsum i`, whose
  sizes are written `n'_{i,l} + 1`. The proof takes each `C_i` apart, writes each size as
  `(size - 1) + 1` using its positivity, and chooses the data for all `i`.
- `isTempered_of_isSquareIntegrable`: a square-integrable representation is tempered
  (`isTemperedModCenter_of_squareIntegrable`).

## The operators along the segment parameter

- `segment_restricted_holomorphic_ne_zero`: under condition (a) at `t`, the restriction of
  every `N(σ, π', ·)` along `λ'` is holomorphic at `t` with nonzero values. This combines
  `segment_holomorphic_ne_zero` with `restricted_holomorphic_ne_zero_of_normalized`. The map
  `λ'` is affine with integral linear part (`segmentParameter_reindex_affine`).
- `segment_moved_restricted_holomorphic`: the restriction of `N(w, w'π', ·)` along `w'λ'` is
  holomorphic at every `t`, by `segment_moved_holomorphic` and
  `isHolomorphicAt_restricted_of_isRegularAt`. It is typed with target `(ww')π'`.
- `segmentParameter_dominant_gap`: let `t₀_i = -(M + 1) i` with `M = ∑ k_i`. Then entries of
  `λ(t₀)` in increasing positions differ by at least `1` in real part. Within segment `i`,
  copies `c < d` differ by `d - c ≥ 1`. For segments `i < j` the difference is at least
  `(M + 1)(j - i) - k_i/2 - k_j/2 ≥ 1`.
- `segment_moved_exists_restrictedPresentation`: for every permutation `ρ`, the restriction
  of `N(ρ, w'π', ·)` along `w'λ'` has a presentation. At `t₀` the parameter `w'λ'(t₀)` lists
  `λ(t₀)` in increasing positions. So the refined parameter `z` satisfies
  `-1 < Re(z_a - z_b)` for `a < b` (`refinedParameter_neg_one_lt` with `ε = 0`), and
  `squareIntegrableRefinement_holomorphic_ne_zero` gives holomorphy at `w'λ'(t₀)`. A
  presentation regular there restricts along `w'λ'`.
- `isOpen_segmentConditions`: conditions (a) and (c), for a fixed `ε`, define an open set of
  parameters `t`.

## The inputs of the diagram

- `segment_reversal_factorization`: the factorization `E(t) ∘ D(t)` of the restricted
  reversal through `I(J, t)`, typed with target `(ww')π'`. It is
  `genericSegmentDiagram_reversalInputs`, with the square-integrable factors tempered.
- `segment_final_exists_presentation`: under condition (b), the restriction of
  `N(σ, (ww')π', ·)` along `ww'λ'` has a presentation
  (`genericSegmentDiagram_exists_finalPresentation`).
- `segment_fourth_exists_presentation`: the restriction of `N(σw, w'π', ·)` along `w'λ'` has
  a presentation, by `segment_moved_exists_restrictedPresentation` with `ρ = σw`.
- `segment_fourth_exists_value_ne_zero`: under conditions (a), (b) and (c) at `s`, this
  restriction has a nonzero value at `s`. Let `U` be the open set where (a) and (c) hold.
  On `U`, the restrictions of `N(w', π', ·)`, `N(ww', π', ·)`, `N(σww', π', ·)` and
  `N(w, w'π', ·)` are holomorphic. There the values of `N(w, w'π', ·)` and `N(ww', π', ·)`
  have the same image (`segment_restricted_range_eq`). So `segmentDiagram_fourth_isHolomorphicAt`
  gives holomorphy at `s`, and `segmentDiagram_fourth_exists_value_ne_zero` gives a nonzero
  value, since the values of `N(σww', π', ·)` at `s` are nonzero.
- `hasSegmentDiagramInputs_segment`: the conjuncts of `HasSegmentDiagramInputs` for `π'`,
  `J`, `w'`, `w`, `σ`, `θ = λ'` and the identity at `s`, from the statements above and
  `segment_restricted_range_eq` at `s`.
- `genericSegmentDiagramInputs`: the generic blocks are irreducible and admissible, and
  `exists_literalRefinement` puts their presentations in literal form.
