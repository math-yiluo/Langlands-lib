# Equality of the images of `A₂` and `A₃` (MW §I.11)

The module `Langlands.Representation.NormalizedIntertwining.GenericSegmentRangeEquality`
proves the equality `Im A₂ = Im A₃` of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*
(Ann. Sci. ÉNS 22, 1989), §I.11, p. 642. Here `A₂ = N(w, w'π', w'λ')` and
`A₃ = N(ww', π', λ')`. It first proves the equality for full normalized values, then for
the values of the restricted families `H₂` and `H₃` of `segmentDiagram_of_reversalFactorization`
(module `SegmentDiagramDescent`). Each
theorem takes the hypotheses it uses among `NormalizedCocycleStatement`,
`TemperedHolomorphyStatement` and `SquareIntegrableSegmentDiagramStatement`.
`RefinedIntertwiningAtPointStatement` enters through the Library theorem
`refinedIntertwiningAtPoint`.

## The refined lists

`refined_range_eq`: let `π` be irreducible admissible blocks with
`π_i ≅ δ_{i,1}[v_{i,1}] × ⋯` and irreducible admissible `δ_{i,j}`. Let `Z` be the flattened
list of the `δ_{i,j}` with refined parameter `z` of `s`, and let `τ_σ = refinedPermutation`.
Take permutations `α, β, γ, y₁` of the refined list with `y₁ = α τ_{w'}` and
`τ_{ww'} τ_{w'}⁻¹ = γβα`. Suppose that:

- every `N(ρ, Z, z)` is holomorphic;
- the operators `N(α, τ_{w'}Z, τ_{w'}z)`, `N(γβ, y₁Z, y₁z)`, `N(β, y₁Z, y₁z)`,
  `N(γ, β(y₁Z), β(y₁z))` and `N(τ_{ww'} τ_{w'}⁻¹, τ_{w'}Z, τ_{w'}z)` are holomorphic;
- `ChainRangeLe ψ ν Z z y₁ β` holds.

Then values `A₂` of `N(w, w'π, w's)` and `A₃` of `N(ww', π, s)` have the same image.

The proof runs as follows.

1. `A₃ = A₂ ∘ A₁` for a value `A₁` of `N(w', π, s)`, which is holomorphic by
   `refinedIntertwiningAtPoint`. This is `normalizedValue_comp`, and it gives
   `Im A₃ ⊆ Im A₂`.
2. By `refinedIntertwiningAtPoint`, `A₃` corresponds to a value `Y₃` of `N(τ_{ww'}, Z, z)`
   under equivalences of the induced representations.
3. On the refined list of `w'π`, refined with `permutedRefinement`, the refined permutation of
   `w` is `τ_{ww'} τ_{w'}⁻¹`. This uses the equalities of `RefinedPermutationTransport` and
   `normalized_transport`. So `A₂` corresponds to a value `Y₂` of
   `N(τ_{ww'} τ_{w'}⁻¹, τ_{w'}Z, τ_{w'}z)`.
4. `normalized_rangeEquiv_of_chain` (with `μ = τ_{w'}`) carries `Im Y₂` into `Im Y₃`.
5. Composing the equivalences gives an injective intertwining map from `Im A₂` into `Im A₃`
   (`exists_injective_rangeMap_of_commuting`).
6. The common target `I((ww')π, (ww')s)` is admissible (`induced_isAdmissible`) because its
   inducing blocks are a reordering of the admissible blocks of `π`. In this representation
   the inclusion `Im A₃ ⊆ Im A₂` and the injective map give equality
   (`Subrepresentation.eq_of_le_of_injective_of_isAdmissible`).

`refined_moved_holomorphic` isolates step 3 for holomorphy: if
`N(τ_{ww'} τ_{w'}⁻¹, τ_{w'}Z, τ_{w'}z)` is holomorphic, so is `N(w, w'π, w's)`.

## The segment list

In the remaining theorems `π'` is the list `w'⁻¹(π_1, …, π_1, …, π_m, …, π_m)` with `k_i + 1`
copies of `π_i`, and `λ'(t) = w'⁻¹ λ(t)` (`segmentParameter`). Here `w` is the reversal of
every segment (`segmentShapeReversal`, which is `segmentReversal`). Each `π_i` is irreducible
and admissible with `π_i ≅ δ_{i,1}[v_{i,1}] × ⋯` on the shape `literalRefinementShape`.
The `δ_{i,l}` are irreducible, unitarizable and square-integrable, with `|v_{i,l}| < 1/2` and
`ε ≤ 1 - 2|v_{i,l}|`. Condition (a) is `-ε < Re(λ'(t)_{j₁} - λ'(t)_{j₂})` for `j₁ < j₂`;
condition (c) is `-ε < Re(t_i - t_j)` for `i < j`.

- `segment_range_eq`: under (a) and (c), full values `A₂` of `N(w, w'π', w'λ'(t))` and `A₃` of
  `N(ww', π', λ'(t))` have the same image. It applies `refined_range_eq` with
  `α = flatSegmentRegrouping`, `β = flatSegmentReversal`, `γ = flatSegmentUngrouping` and
  `y₁ = flatSegmentArrangement`. The two equations hold by group calculus. The holomorphy of
  the refined operators comes from `refinedParameter_normalizedHolomorphic` and the lemmas of
  `GenericSegmentRangeHolomorphy`. The image comparison is `flatSegment_chainRangeLe`.
- `segment_moved_holomorphic`: `N(w, w'π', w'λ'(t))` is holomorphic at every `t`, by
  `refined_moved_holomorphic` and `flatSegmentMove_reversal_holomorphic`.
- `segment_holomorphic_ne_zero`: under (a), every `N(σ, π', λ'(t))` is holomorphic and its
  values are nonzero. This is `squareIntegrableRefinement_holomorphic_ne_zero` with
  `refinedParameter_neg_one_lt`.

## Restricted families

`isNormalizedValue_of_restricted`: let `θ₀` be affine with integral linear part. If
`N(σ, π, θ₀(s))` is holomorphic, every value at `s` of its restriction along `θ₀` is a value
of `N(σ, π, θ₀(s))`. It combines `isValueAt_restricted_of_isRegularAt` with the uniqueness of
restricted values (`restrictedNormalizedValue_unique`). The parameter maps `λ'` and `w'λ'` are
affine by `segmentParameter_reindex_affine`. Hence:

- `segment_restricted_isNormalizedValue`: under (a), a value at `t` of the restriction of
  `N(σ, π', ·)` along `λ'` is a value of `N(σ, π', λ'(t))`;
- `segment_moved_restricted_isNormalizedValue`: a value at `t` of the restriction of
  `N(w, w'π', ·)` along `w'λ'` is a value of `N(w, w'π', w'λ'(t))`;
- `segment_restricted_range_eq`: under (a) and (c) at `t`, a value at `t` of the restriction of
  `N(w, w'π', ·)` along `w'λ'` and a value at `t` of the restriction of `N(ww', π', ·)` along
  `λ'` have the same image. The first family is typed with target `(ww')π'`, as `H₂` in
  `segmentDiagram_of_reversalFactorization` (module `SegmentDiagramDescent`) and in
  `segmentDiagram_fourth_isHolomorphicAt`. In `GenericSegmentDiagramStatement` this family has
  the target `w(w'π')`, which is definitionally `(ww')π'`.
