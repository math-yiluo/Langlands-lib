# Adjoints of normalized intertwining operators

## Statement

`AdjointStatement` says the following. Let `π_1, …, π_m` be irreducible admissible
representations of the blocks of `B`, with invariant positive definite Hermitian forms
`h_i` (the Library's `InvariantPositiveForm`; their existence is unitarizability). Let
`σ ∈ S_m` and let `H` be a form on `⊗_i V_{π_{σ⁻¹ i}}`, conjugate-linear in the first and
linear in the second variable, with `H(⊗_i v_i, ⊗_i w_i) = ∏_i h_{σ⁻¹ i}(v_i, w_i)`. Let
`μ` be a Haar measure on `K = GL_N(O_F)` (on its Borel sets). Let `A` be a value of
`N(σ, π, ·)` at `s` and `A'` a value of `N(σ⁻¹, σπ, ·)` at `-σs̄`, the parameter with
coordinate `i` equal to `-conj(s_{σ⁻¹ i})`. Then for every `f ∈ I(π, s)` and every
`g ∈ I(σπ, -σs̄)`

`∫_K H(g(k), (A f)(k)) dμ(k) = ∫_K H((A' g)(k), f(k)) dμ(k)`,

where on the right `(A' g)(k) ∈ ⊗_i V_{π_i}` and `f(k)` are moved to `⊗_i V_{π_{σ⁻¹ i}}`
by the reindexings of the tensor factors (Mathlib's `PiTensorProduct.reindex`). So the right
side is the pairing of `A' g ∈ I(π, -s̄)` with `f ∈ I(π, s)` for the form
`⊗_i h_i`, and the left side the pairing of `g` with `A f`.

`F : PadicField p` carries its canonical topological datum, `ψ` is a unitary additive
character of `F`, and `ν ∈ LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ`
is a Haar measure on `F` self-dual for `ψ`. The blocks are smooth representations in the
universe `max uF uV`, as the Library's Rankin–Selberg factors require. The operators
`N(σ, π, s)`, their presentations, holomorphy and values are those of the modules
`Langlands.Representation.NormalizedIntertwining.Basic` and
`Langlands.Representation.NormalizedIntertwining.Normalized`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, property (4), printed p. 607: the adjoint of `N(σ, π, s)` is
  `N(σ⁻¹, σπ, -σs̄)`. MW state on printed p. 608 that (4) is immediate.

## Remarks

- `I(π, -s̄)` and `I(π, s)` are in duality by `(f', f) ↦ ∫_K H_π(f'(k), f(k)) dk`: the
  product of the twist `|det|^{s}` with the conjugate of `|det|^{-s̄}` is trivial, and the
  two half-moduli multiply to `δ_P`, so the integrand is the restriction to `K` of a
  function on `P \ G` of the right covariance. The statement is MW's (4) for these pairings.
- The normalization of `μ` multiplies both sides by the same constant.
- This module states the property and does not prove it.
