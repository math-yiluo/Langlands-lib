# Image comparisons for square-integrable segments (MW §I.8, §I.11)

The module `Langlands.Representation.NormalizedIntertwining.GenericSegmentRange` provides
the image comparison that Mœglin and Waldspurger, *Le spectre résiduel de GL(n)* (Ann. Sci.
ÉNS 22, 1989), take from the square-integrable case of Lemma I.8 in §I.11, p. 642. It also
gives the form of the chain of `NormalizedRangeChain` used there. The cocycle relation
`NormalizedCocycleStatement`, the tempered holomorphy statement `TemperedHolomorphyStatement`
and the square-integrable segment diagram `SquareIntegrableSegmentDiagramStatement` are
hypotheses of the theorems that need them.

## The comparison predicate

`ChainRangeLe ψ ν Z z y β` states that the image of every value of `N(β, yZ, yz)` lies in the
image of every value of `N(βy, Z, z)`: for values `A`, `A'` and every `f` there is `g` with
`A' g = A f`. `chainRangeLe_transport` shows that the predicate is invariant under
heterogeneous equality of the rank, the block shape, the blocks, the parameter and the two
permutations. The proof substitutes the equalities.

## The square-integrable case of Lemma I.8

`squareIntegrableSegment_chainRangeLe`: let `δ_1, …, δ_m` be irreducible, unitarizable and
square-integrable representations. Let `π'` be the segment list `w'⁻¹(δ_1, …, δ_1, …, δ_m)`,
with `k_i + 1` copies of `δ_i` and parameter `λ'(s) = w'⁻¹ λ(s)`, and let `w` be the reversal
of every segment (`segmentReversal`). Suppose that `-1 < Re(λ'(s)_{j₁} - λ'(s)_{j₂})` for
`j₁ < j₂` and `-1 < Re(s_i - s_j)` for `i < j`. Then `ChainRangeLe ψ ν π' λ'(s) w' w` holds.

The proof applies `SquareIntegrableSegmentDiagramStatement` with `σ` the identity. The representations
`J_i` it needs are the images of values of `N(Fin.revPerm, (δ_i, …, δ_i), (k_i/2, …, -k_i/2))`.
For an inversion `a < b` of `Fin.revPerm` in source order, the real parameter difference is
`(k_i/2 - a) - (k_i/2 - b) = b - a > 0`. This verifies the strip inequality for
`normalizedHolomorphic_of_neg_one_lt` and gives the required regular values. The parameter maps
`t ↦ λ'(t)` and `t ↦ w'λ'(t)` are affine with integral linear part. A value of the full
operator at a regular point is therefore a value of the restricted family
(`isValueAt_restricted_of_isRegularAt`). By the conclusion of the diagram, the image of the
restricted `N(w, w'π', ·)` at `s` is `E(s)(I(J, s))`. The restricted `N(ww', π', ·)` at `s`
maps onto that image. `segmentPosition_lt_of_lt` supplies the hypothesis
that the identity keeps the copies of each segment in increasing positions.

## The chain with composite permutations

`normalized_rangeEquiv_of_chain`: let `Z` be irreducible admissible blocks with parameter
`z`, and let `μ, α, β, γ, y₁, σ₂, σ₃` be permutations with `y₁ = αμ`, `σ₂ = γβα` and
`σ₃ = σ₂μ`. Suppose that the operators `N(α, μZ, μz)`, `N(γβ, y₁Z, y₁z)`, `N(β, y₁Z, y₁z)`,
`N(γ, β(y₁Z), β(y₁z))` and `N(βy₁, Z, z)` are holomorphic, and that
`ChainRangeLe ψ ν Z z y₁ β` holds. Then for values `Y₂` of `N(σ₂, μZ, μz)` and `Y₃` of
`N(σ₃, Z, z)` there is an equivalence `dst` of the target representations such that every
`dst (Y₂ f)` is a value `Y₃ g`. After substituting `σ₂` and `σ₃`, `dst` is the identity and
the inclusion is `normalized_range_le_of_chain`.
