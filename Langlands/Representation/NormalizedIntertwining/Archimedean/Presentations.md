# Products and segment quotients of blocks of `GL_n(ℝ)` and `GL_n(ℂ)`

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.5, printed p. 612. For a discrete series `δ` of `GL(N, F)` and `a, b ∈ ℝ`
  with `b - a ∈ ℕ`, `[a, b] = {a + t : 0 ≤ t ≤ b - a}` is a segment, and `J(δ, a, b)` is
  the irreducible quotient of the induced representation `δ[b] × ⋯ × δ[a]`.
- MW §I.10, printed p. 639, and §I.11, printed p. 640, which present irreducible unitary
  representations as products `J(δ_1, -b_1, b_1)[v_1] × ⋯ × J(δ_m, -b_m, b_m)[v_m]` and
  generic ones as `δ_1[v_1] × ⋯ × δ_q[v_q]`, and speak of the image `J(π, a, b)` of a
  normalized intertwining operator as a representation.

This module supplies the relations used to state these presentations for blocks of
`GL_n(ℝ)` and `GL_n(ℂ)` (module
`Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`). Isomorphism of
representations is read as isomorphism of their `(𝔤, K)`-modules. Throughout, a map of
`(𝔤, K)`-modules is a member of the Library's submodule
`Langlands.Archimedean.HarishChandraPair.coefficientIntertwiners` of linear maps commuting
with the actions of `K` and of the complexified Lie algebra.

## Definitions

- `repeatedShape k d hd h` is the block shape `(d, …, d)` of `n = (k + 1) d`, with `k + 1`
  blocks of size `d`. It has the blocks of the Library's `BlockShape.uniform (k + 1) d`, a
  shape of `(k + 1) d`, and is a shape of `n` through `h : (k + 1) d = n`.
- `IsProductPresentation π C τ v`: the block `π` of `GL_n(F)` is isomorphic to
  `τ_1[v_1] × ⋯ × τ_q[v_q]` for the shape `C` of `n`, blocks `τ_l` and real exponents
  `v_l`. Some bijective map of `(𝔤, K)`-modules carries the `K`-finite functions of
  `I(τ, v)` (`inducedKFinite τ v` with the real `v_l` as complex parameters) onto the
  `(𝔤, K)`-module of `π`.
- `IsSegmentQuotient J δ k hd h a`: the block `J` of `GL_n(F)`, `n = (k + 1) d`, is MW's
  `J(δ, a, a + k)` for a block `δ` of `GL_d(F)`. The `(𝔤, K)`-module of `J` is irreducible
  and admissible, and some surjective map of `(𝔤, K)`-modules goes from the `K`-finite
  functions of `δ[a + k] × δ[a + k - 1] × ⋯ × δ[a]` onto it. The induction is
  `I(δ, …, δ; s)` on `repeatedShape k d`, with `s_c = a + k - c` for `c = 0, …, k`. When
  `δ` is a discrete series, the exponents decrease and the induced representation is a
  standard module, whose irreducible quotient is unique up to isomorphism by the Langlands
  classification. The relation then characterizes `J(δ, a, a + k)` up to isomorphism.
- `IsIsomorphicToRange ρ π ρ' π' A`: the `(𝔤, K)`-module `(ρ, π)` is isomorphic to the
  image of the linear map `A` into the `(𝔤, K)`-module `(ρ', π')`. Some injective map of
  `(𝔤, K)`-modules into `(ρ', π')` has the same image as `A`. When `A` is a map of
  `(𝔤, K)`-modules its image is a `(𝔤, K)`-submodule, and this is the usual meaning.
- `HasIrreducibleImage ρ π A`: the image of the map `A` out of `(ρ, π)` is irreducible.
  The kernel of `A` is a proper subspace, and every `(𝔤, K)`-submodule (the Library's
  `IsGKSubmodule`) containing it is the kernel or everything. For a map of
  `(𝔤, K)`-modules this says that the image, the quotient by the kernel, is a nonzero
  irreducible `(𝔤, K)`-module.

## Scope

This module contains definitions only.
