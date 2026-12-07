# Uniform moderate growth of the K-finite functions of irreducible admissible blocks

## Statement

`blockUniformModerateGrowthFor` proves `BlockUniformModerateGrowthFor F` for
every `RCLike` field `F`, and `blockUniformModerateGrowth` proves
`BlockUniformModerateGrowth`, the conjunction over `ℝ` and `ℂ`. Both statements
are defined in
`Langlands.Representation.NormalizedIntertwining.Archimedean.PresentationCompositionInputs`;
the theorems are in the namespace `Langlands.NormalizedIntertwining.Archimedean`.

The statement says: for every `n` and every irreducible admissible block `b` of
`GL_n(F)` there is an exponent `r : ℕ` such that every `K`-finite function `v`
of `b` satisfies `‖v g‖ ≤ C · unitHeight(g)^r` for all `g ∈ GL_n(F)`, with a
constant `C` depending on `v`. Here `unitHeight g = max 1 (max ‖g‖ ‖g⁻¹‖)`.
Each function of a block has moderate growth with its own exponent (the field
`Block.moderateGrowth`); the point is that one exponent serves for all
`K`-finite functions at once. This is the uniform moderate growth of the
`K`-finite vectors of an irreducible Harish-Chandra module realized in
functions of moderate growth, part of Harish-Chandra's theory of `K`-finite,
`Z(𝔤)`-finite functions (N. R. Wallach, *Real Reductive Groups I*, Academic
Press, 1988).

## Proof

The Library module
`Langlands.Representation.NormalizedIntertwining.Archimedean.BlockUniformGrowth`
proves `BlockUniformGrowth.exists_uniform_hasWordGrowth`: for an irreducible
admissible block `π` there is `N` such that every `K`-finite function `f` of
`π` satisfies `HasWordGrowth N f`, that is, for every word `Xs` of matrices the
iterated right derivative `iteratedRightDerivative F Xs f` is bounded by a
nonnegative constant times `unitHeight(g)^N`.

`blockUniformModerateGrowthFor` takes `r = N` and, for a `K`-finite function
`v`, applies this bound to the empty word `[]`. The iterated right derivative
along the empty word is `v` itself by definition (a fold over the empty list),
so the bound is the required inequality `‖v g‖ ≤ C · unitHeight(g)^N`; the
nonnegativity of `C` is not needed. `blockUniformModerateGrowth` is the pair of
the instances `F = ℝ` and `F = ℂ`.
