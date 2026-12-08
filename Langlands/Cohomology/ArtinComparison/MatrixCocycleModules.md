# Finite locally free modules glued from matrix cocycles

Let `X` be a scheme, `U a` (for `a` in a type `ι`) opens of `X`, `κ a` finite types, and
`g a b` matrices indexed by `κ a × κ b` with entries regular functions on `U a ⊓ U b`, forming a
regular matrix cocycle (`IsRegularMatrixCocycle U g`, module
`Langlands.Cohomology.ArtinComparison.ProperGAGAFrames`): `g a a = 1`, and
`g a b * g b c = g a c` after restriction to `U a ⊓ U b ⊓ U c`. The namespace
`Langlands.Cohomology.ArtinComparison.MatrixCocycle` constructs the `𝒪_X`-module `sheaf g`
glued from `g`, with a frame on each `U c` whose frame changes are the matrices `g`, and shows
that it is finite locally free when the `U a` cover `X`. This is the classical construction of
a vector bundle from transition functions, written so that the frames are explicit.

## Construction

The coordinate indices are the pairs `⟨a, k⟩` with `k : κ a`; the chart of `⟨a, k⟩` is `U a`
(`chart U κ`). The Library sheaf `famSheaf (chart U κ)`
(`Langlands.AlgebraicGeometry.Picard.CocycleGluing`, module
`Langlands.AlgebraicGeometry.Picard.CocycleLineBundleProof`) has as sections over `V` the
families of regular functions `s ⟨a, k⟩` on `V ⊓ U a`.

- `Compat g s`: on every open `W` inside `V ⊓ U a` and `V ⊓ U b`, the restricted coordinate
  vectors satisfy `s a = g a b * s b`.
- `submodule g`: the compatible families form a subsheaf of modules of `famSheaf (chart U κ)`.
  Compatibility is preserved by `0`, sums, scalar multiples (`compat_zero`, `compat_add`,
  `compat_smul`) and restriction (`compat_res`), and it is a local condition: an equation of
  regular functions on `W` holds if it holds on the members of an open cover of `W`
  (`CocycleGluing.eq_of_local`). `cocycle_res` is the cocycle identity restricted to any open inside a triple
  overlap.
- `sheaf g := (submodule g).toSheafOfModules`. A section `m` over `V` has coordinates
  `coord g m`, built from a compatible family by `mk`; `coord` is additive, linear over
  `Γ(X, V)`, compatible with restriction and injective (`coord_add`, `coord_smul`,
  `coord_restrict`, `ext_coord`, `coordₗ`).

## Frames

Fix a chart `c` and an open `V ≤ U c`.

- `gen g c hV k`: the family whose coordinate vector on the chart `U a` is the restriction to
  `V ⊓ U a` of the `k`-th column of `g a c`. It is compatible by the cocycle identity
  (`gen_compat`), so it defines a section `genSec g hg c hV k` of `sheaf g` over `V`. These
  sections are compatible with restriction (`map_genSec`).
- `coord_sum_genSec`: the section `∑ k, x k • genSec g hg c hV k` has coordinate vector
  `g a c * x` on the chart `U a` (the family `lift g c hV x`).
- `sum_genSec_bijective`: the map `x ↦ ∑ k, x k • genSec g hg c hV k` from `Γ(X, V)^(κ c)` to
  the sections of `sheaf g` over `V` is bijective. Injectivity: the coordinate vector of the sum
  on the chart `U c` is `g c c * x = x` restricted to `V ⊓ U c = V`. Surjectivity: a section `m`
  is the sum with `x` its coordinate vector on the chart `U c`, because compatibility of `m`
  gives `m a = g a c * m c` on each `V ⊓ U a`.
- `frame g hg c : free (κ c) ≅ (sheaf g).over (U c)`: the frame given by the sections
  `genSec g hg c (le_refl _) k`, built with `LocalFrame.ofSections` (module
  `Langlands.Cohomology.ArtinComparison.AnalyticFrameCoordinates`) from
  `sum_genSec_bijective`. Its basis over `V ≤ U c` is `genSec g hg c hV`
  (`frameBasis_frame`).
- `genSec_eq_sum`: over `V` inside `U a` and `U b`, the `k`-th generator of chart `a` equals
  `∑ j, g b a j k • genSec g hg b hb j`, again by the cocycle identity.
- `frameChange_frame`: consequently the matrix
  `LocalFrame.frameChange (frame g hg b) (frame g hg a)` over `V`, whose columns are the
  coordinates in the frame of chart `b` of the sections of the frame of chart `a`, is `g b a`
  restricted to `V`.
- `isFiniteLocallyFreeModule_sheaf`: if `⨆ a, U a = ⊤`, then `sheaf g` is finite locally free:
  every point lies in some `U c`, and `frame g hg c`, reindexed by `Fin (Fintype.card (κ c))`,
  trivializes `sheaf g` there.
