# Induced representations along permuted and equal data

Module `Langlands.Representation.NormalizedIntertwining.PermutedDataTransport`.

Elementary facts about the spaces `I(ρ, s)` of `induced` (module `Basic`) and the data
`(B, ρ, s)` (block shape, blocks, exponents) they are built from. Nothing here depends on segments:
the statements hold for every block shape over a p-adic field. The module imports
`BlockDiagonalTransport` (for `inducedCast`) and `Normalized` (for `IsNormalizedPresentation`).

## Declarations

- `induced_ext`: two elements `f, f'` of `I(ρ, s)` are equal when `inducedEval f g =
  inducedEval f' g` for every `g ∈ GL_N(F)`.
- `inducedCast_heq`: the cast `inducedCast T h hρ hst f` along an equality of shapes `B = D` with
  heterogeneously equal blocks and exponents is heterogeneously equal to `f`.
- `exists_heq_induced`: along such equalities, every element of `I(ρ, s)` has a heterogeneously
  equal element in `I(ρ', s')`.
- `heq_apply_of_heq`: heterogeneously equal parameter maps `s : (κ → ℂ) → Fin D.length → ℂ`,
  `s'` over equal shapes `D = D'` take heterogeneously equal values at every point.
- `permutedShape_permutedShape`, `permutedBlocks_permutedBlocks`,
  `permutedParameter_permutedParameter`: permuting by `a` and then by `b` is permuting by the
  product `b * a` (definitionally, for shapes; as heterogeneous equalities, for blocks and
  exponents).
- `range_eq_of_natural`: let `π` be blocks on `B`, `w'`, `w` permutations and `θ` a parameter map.
  A value `A₂` at `t` of the restricted normalized presentation of `N(w, w'π, ·)` along `w'θ` can be
  typed with target `(w w')π` and `(w w')θ(t)`, since the two targets agree after unfolding
  `permutedShape (permutedShape B w') w`. If, in the natural typing, every value `A₂` and every value
  `A₃` of `N(w w', π, ·)` along `θ` at `t` have pointwise the same elements (every `A₃ f` is some
  `A₂ x` and conversely, compared through `inducedEval`), then in the typing with target `(w w')π`
  the ranges are equal: `A₂.range = A₃.range`. The proof compares the ranges as submodules and
  uses `induced_ext`.
