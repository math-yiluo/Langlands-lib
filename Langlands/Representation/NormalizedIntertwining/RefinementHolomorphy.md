# Holomorphy of normalized intertwining operators through a refinement of the blocks

## Statement

`RefinementHolomorphyStatement` says the following. Let `π_1, …, π_m` be irreducible
admissible representations of the blocks of `B`. For every block `i` let `S_i` be a block
shape of `B.size i` (a refinement of the block), `ρ_{i,1}, …, ρ_{i,r_i}` irreducible
admissible representations of the blocks of `S_i` and `v_{i,1}, …, v_{i,r_i}` real numbers
such that

`π_i ≅ ν^(v_{i,1}) ρ_{i,1} × ⋯ × ν^(v_{i,r_i}) ρ_{i,r_i}`

(`twistedProductInduced (S i) (ρ i) (v i)`, normalized induction from the standard upper
parabolic of `S_i`, `ν = |det|`). Let `B.flatten S` be the concatenated shape, numbered by the
pairs `(i, k)` in lexicographic order through `B.flattenBlockEquiv S`, `ρ'` the flattened
blocks `ρ_{1,1}, …, ρ_{1,r_1}, …, ρ_{m,r_m}`, and for `s ∈ ℂ^m` let `s'` be the parameter
equal to `s_i + v_{i,k}` at the block `(i, k)`. If for every permutation `σ'` of the
flattened blocks `N(σ', ρ', ·)` is holomorphic at `s'` (`IsNormalizedHolomorphicAt`) with all
its values there (`IsNormalizedValue`) nonzero, then for every `σ ∈ S_m` the operator
`N(σ, π, ·)` is holomorphic at `s` with all its values there nonzero.

`F : PadicField p` carries its canonical topological datum, `ψ` is a unitary additive
character of `F`, and `ν ∈ LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ`
is a Haar measure on `F` self-dual for `ψ`. The blocks `π_i` and `ρ_{i,k}` are smooth
representations in the universe `max uF uV`. The operators, their presentations, holomorphy
and values are those of the modules `Langlands.Representation.NormalizedIntertwining.Basic`
and `Langlands.Representation.NormalizedIntertwining.Normalized`; both `I(π, s)` and the
twisted products twist by positive powers of `ν`, so that `π_i ⊗ ν^(s_i)` is the product of
the `ν^(s_i + v_{i,k}) ρ_{i,k}`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.10, printed p. 639: after writing every unitary `π_j` as a product of Speh
  representations `J(δ_i, -b_i, b_i)[v_i]`, MW state that "un argument facile, déjà donné en
  I.8, montre que le comportement de `N(σ, π, ·)` en `s` est le même que celui de
  `N(σ', J, ·)` en `0`", where `σ'` permutes the intervals of Speh pieces of the `π_j` so that
  the interval of `π_j` precedes that of `π_h` exactly when `σ(j) < σ(h)`, the imaginary
  parts of the `s_j` are moved into the discrete series and their real parts and the
  exponents `v_i` into the segments of the pieces.
- This statement is that argument for arbitrary irreducible admissible pieces with real
  exponents, with the parameter kept complex: the pieces carry the parameter `s_i + v_{i,k}`.

## Remarks

- The argument behind the statement: induction in stages identifies the induced
  representation of `π` at `s` with that of `ρ'` at `s'`; for the permutation `σ'` that
  moves the pieces of each `π_i` together, in their order, as `σ` moves `π_i`, it carries
  the standard intertwining integral of `σ` to that of `σ'`, since the inversions of `σ'`
  are the pairs of pieces of the pairs in `inv(σ)`. The Rankin–Selberg factors are defined
  in the Library through Langlands data; an irreducible product of irreducible
  representations has as Langlands datum the union of those of its factors, so the
  L-factors and ε-factors of the pairs `(π_i, π_j)` are the products of those of the pairs of
  pieces, and the normalizing factors agree. The hypothesis is assumed for every `σ'`,
  although this argument uses it for that one.
- The irreducibility of the `π_i` and of the pieces is needed for the normalizing factors,
  which are defined through Langlands data.
- This module states the property and does not prove it.
