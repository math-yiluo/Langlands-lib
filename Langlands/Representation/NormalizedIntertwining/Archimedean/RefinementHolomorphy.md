# Holomorphy of the archimedean normalized intertwining operators through a refinement of the blocks

## Statement

`RefinementHolomorphyStatement` is the conjunction of
`RefinementHolomorphyFor ℝ realParameterSystem` and
`RefinementHolomorphyFor ℂ complexParameterSystem`. For `F = ℝ` or `ℂ` with its parameter
system `S`, `RefinementHolomorphyFor F S` says the following. Let `a ∈ Fˣ` and let
`π_1, …, π_m` be irreducible admissible blocks (`IsIrreducibleAdmissible`) of a block
shape `B` of `N`. For every block `i` let `C_i` be a block shape of `B.size i` (a
refinement of the block), `ρ_{i,1}, …, ρ_{i,r_i}` irreducible admissible blocks of `C_i`
and `v_{i,1}, …, v_{i,r_i}` real numbers such that

`π_i ≅ ρ_{i,1}[v_{i,1}] × ⋯ × ρ_{i,r_i}[v_{i,r_i}]`

(`IsProductPresentation (π i) (C i) (ρ i) (v i)` of the module
`Langlands.Representation.NormalizedIntertwining.Archimedean.Presentations`: a bijective
map of `(𝔤, K)`-modules from the `K`-finite functions of `I(ρ_i, v_i)` onto the
`(𝔤, K)`-module of `π_i`). Let `B.flatten C` be the concatenated shape, numbered by the
pairs `(i, k)` in lexicographic order through `B.flattenBlockEquiv C`, `ρ'` the flattened
blocks `ρ_{1,1}, …, ρ_{1,r_1}, …, ρ_{m,r_m}`, and for `s ∈ ℂ^m` let `s'` be the parameter
equal to `s_i + v_{i,k}` at the block `(i, k)`. If for every permutation `σ'` of the
flattened blocks `N(σ', ρ', ·)` for the additive character `ψ_a` is holomorphic at `s'`
(`IsNormalizedHolomorphicAt S a`) with all its values there (`IsNormalizedValue S a`)
nonzero, then for every `σ ∈ S_m` the operator `N(σ, π, ·)` for `ψ_a` is holomorphic at
`s` with all its values there nonzero.

The blocks, presentations, holomorphy and values, and the operators are those of the
modules `Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`,
`Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor`,
`Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized` and
`Langlands.Representation.NormalizedIntertwining.Archimedean.Presentations`. Both `I(π, s)`
and the products twist by `π_i[s_i] = π_i ⊗ |det|^{s_i}`, so that `π_i[s_i]` is the product
of the `ρ_{i,k}[s_i + v_{i,k}]`. The flattening `B.flatten C` and `B.flattenBlockEquiv C`
are those of the module `Langlands.Representation.CuspidalSupport.MinimalJacquetProof`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.10, printed p. 639: after writing every unitary `π_j` as a product of Speh
  representations `J(δ_i, -b_i, b_i)[v_i]`, MW state that "un argument facile, déjà donné en
  I.8, montre que le comportement de `N(σ, π, ·)` en `s` est le même que celui de
  `N(σ', J, ·)` en `0`", where `σ'` permutes the intervals of Speh pieces of the `π_j` so that
  the interval of `π_j` precedes that of `π_h` exactly when `σ(j) < σ(h)`, the imaginary
  parts of the `s_j` are moved into the discrete series and their real parts and the
  exponents `v_i` into the segments of the pieces. MW's §I.8 and §I.10 treat archimedean
  and non-archimedean `F` alike.
- This statement is that argument for arbitrary irreducible admissible pieces with real
  exponents, with the parameter kept complex: the pieces carry the parameter `s_i + v_{i,k}`.

## Remarks

- The argument behind the statement: induction in stages identifies the `K`-finite
  functions of the induced representation of `π` at `s` with those of `ρ'` at `s'`; for the
  permutation `σ'` that moves the pieces of each `π_i` together, in their order, as `σ`
  moves `π_i`, it carries the standard intertwining integral of `σ` to that of `σ'`, since
  the inversions of `σ'` are the pairs of pieces of the pairs in `inv(σ)`. For `F = ℝ` and
  `ℂ` this uses that the `K`-finite functions of `I(π, s)` are determined by the
  `(𝔤, K)`-modules of the `π_i`, which holds because for admissible blocks the
  `K ∩ M`-finite vectors of the completed tensor product are the algebraic tensor product
  of the `K`-finite vectors, and that the isomorphisms of `(𝔤, K)`-modules given by the
  presentations are compatible with the intertwining integrals. The Rankin–Selberg factors
  are defined in the Library through Langlands parameters; an irreducible product of
  irreducible representations has as Langlands parameter the union of those of its
  factors, so the `L`-factors and `ε`-factors of the pairs `(π_i, π_j)` are the products of
  those of the pairs of pieces, and the normalizing factors agree. The hypothesis is
  assumed for every `σ'`, although this argument uses it for that one.
- The irreducibility of the `π_i` and of the pieces is needed for the normalizing factors,
  which are defined through Langlands parameters.
- The module `Langlands.Representation.NormalizedIntertwining.RefinementHolomorphy` states
  the same property for `p`-adic fields.
- This module states the property and does not prove it.
