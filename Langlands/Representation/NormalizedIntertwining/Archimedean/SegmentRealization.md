# The archimedean segment realization for blocks with unique Langlands parameters

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentRealization`. The
first part is in the namespace `Langlands.NormalizedIntertwining.Archimedean.Stages`, the
second in `Langlands.NormalizedIntertwining.Archimedean`. Notation as in
`SegmentHolomorphy.md` and `SegmentImage.md`.

Three hypotheses on the parameter system `S` and the character `ψ_c` appear throughout:

- `hε`: the `ε`-factors `z ↦ S.pairEpsilon xs ys c z` are entire;
- `hL`, `hE`: the pair `L`- and `ε`-factors do not depend on the order of the blocks
  (`List.Perm`);
- `hperm`: the Langlands parameters of the blocks `π_i` (`S.IsParameter`) are unique up to
  order.

## On the segment shape

- `segment_normalizingFactors_eq`: under `hL`, `hE` and `hperm`, the normalizing factors of
  `w = segmentReversal k` for the blocks `segmentBlocks k π` do not depend on the choice of
  block parameters (`normalizingFactors_eq_of_perm`).
- `segmentRealization_segParam`: let `ψ_i` be base vectors. Let `J_i` be blocks isomorphic
  (`IsIsomorphicToRange`) to the image of a regular value at `ψ_i` of the normalized reversal of
  segment `i` (`IsNormalizedValue S c Fin.revPerm`). Under `hε`, `hL`, `hE`, `hperm` the
  following holds for `H₀ = IsRestrictedPresentation (IsNormalizedPresentation S c w
  (segmentBlocks k π)) (segParam ψ)` on the shape `segmentShape n k`:
  `H₀` is holomorphic at every `t`, and there are maps `E(t)` of `(𝔤, K)`-modules from `I(J, t)`
  to `I(wπ, w λ(t))` with one compact-chart map, injective, with `range E(t) = range A₂` for
  every value `A₂` of `H₀` at `t`.
  Proof: choose the presentations `P_i` of the given values and the embeddings `T_i` of the
  isomorphisms. Holomorphy is `segment_isHolomorphicAt`; `E = segE`, the chart map is
  `segEChart'`, and injectivity is `segE_injective`. A value `A₂` equals the value of the centred
  family (`restrictedPresentation_value_eq`). The cross relation it needs is
  `normalizedPresentation_cross_eq_of_factors_eq` applied to `segFamily_isNormalized`. Its range
  is `range E(t)` by `segE_range`.

## Transport to the shape of the target

- `permutedShape_permutedShape_inv`: `B = permutedShape (permutedShape B σ⁻¹) σ`.
  `permutedBlocks_permutedBlocks_inv_heq`: the blocks agree heterogeneously.
- `segmentRealization_transport`: the conclusion above, for a parameter map `θ`, transfers to any
  shape `B` equal to `segmentShape n k`, with heterogeneously equal permutation, blocks and
  parameter map (`subst`, `cases`).

## The realization

- `SegmentRealizationWith F S Q` is `SegmentRealizationFor F S` with the additional hypothesis
  that every `π_i` has the property `Q`, a predicate on blocks (for instance genericity).
- `segmentRealizationWith_of_perm`: under `hε`, `hL`, `hE` for every `c`, and uniqueness of the
  Langlands parameters of irreducible admissible blocks with property `Q`,
  `SegmentRealizationWith F S Q` holds. Apply `segmentRealization_segParam` with
  `ψ = segBase k`, where `segParam (segBase k)` is `segmentParameter k`, and transport to
  `S₂ = w'(w'⁻¹ S₀)`.
- `segmentRealizationFor_of_perm`: the case `Q = True`, giving `SegmentRealizationFor F S`.
- `segmentRealization_of_perm_offset`: the variant along `t ↦ λ(t + c')` for an offset
  `c' ∈ ℂ^m`. Here `λ = segmentParameter k`, and the `J_i` are images of values at
  `(k_i/2 - j + c'_i)_j`. Apply `segmentRealization_segParam` with `ψ_i(j) = k_i/2 - j + c'_i`
  and transport, using `ψ_i(a) + t_i = (k_i/2 - a) + (t_i + c'_i)`.

## Source

Mœglin–Waldspurger (1989), §I.8, p. 633, and §I.11, p. 640. MW state the realization for unitary
generic `π_i`, where parameter uniqueness is part of the Langlands classification (Knapp 1994,
Theorem 1 (c), p. 400, for `GL_n(ℝ)`; Theorem 4 (c), p. 405, for `GL_n(ℂ)`).
