# Existence of meromorphic presentations of the archimedean unnormalized intertwining operators

## Statement

`UnnormalizedPresentationExistence` is the conjunction of
`UnnormalizedPresentationExistenceFor ℝ` and `UnnormalizedPresentationExistenceFor ℂ`, for
`ℝ` and `ℂ` with their Borel σ-algebras. For `F = ℝ` or `ℂ`,
`UnnormalizedPresentationExistenceFor F` says the following. Let `μ` be a Haar measure on
`F` (`AdditiveHaarMeasure F`), `B` a block shape `N = N_1 + ⋯ + N_m`, and `π_1, …, π_m`
blocks of `GL_{N_i}(F)` (`Blocks F B`) that are irreducible admissible
(`Block.IsIrreducibleAdmissible`). Then for every `σ ∈ S_m` there is a meromorphic family
`P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)` with
`IsUnnormalizedPresentation μ σ π P`.

Concretely, `P` has an entire denominator `den` on `ℂ^m`, not identically zero, numerators
`num s : I(π, s) → I(σπ, σs)` that are maps of `(𝔤, K)`-modules on `K`-finite vectors, and a
numerator on the fixed compact chart `K → (M → ℂ)` that is entire in `s` at every input and
every point. And there is a real `c` such that at every `s ∈ ℂ^m` with `Re(s_i - s_j) > c`
for all `(i, j) ∈ inv(σ)`, `den(s) ≠ 0` and `den(s)⁻¹ num(s)` is the standard intertwining
integral: for every `K`-finite `f ∈ I(π, s)` and every `g ∈ GL_N(F)`, the integral
`∫ f(w_σ⁻¹ n(x) g) dx` over the coordinates of `N_σ`, each with the measure `μ`, converges
absolutely and equals `(den(s)⁻¹ num(s) f)(g)`.

The blocks, the induced representations `I(π, s)`, the compact chart, meromorphic families,
the Weyl representatives `w_σ`, the elements `n(x)` and `IsUnnormalizedPresentation` are
those of the module `Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`.
Since `μ` is arbitrary, the statement covers the Haar measure on `F` self-dual for any
nontrivial additive character, which is the measure MW fix.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, printed p. 607: with `F` carrying the Haar measure self-dual for `ψ`, MW
  introduce the unnormalized intertwining operator
  `M(σ, π, s) : I(π, s) → I(σπ, σs)`, depending meromorphically on `s ∈ ℂ^m`. MW give no
  reference for this at that point.
- J. Arthur, *Intertwining operators and residues I. Weighted characters*, J. Funct. Anal.
  84 (1989), §1, printed pp. 26–27. Formula (1.1) defines the intertwining operator on the
  compact picture (functions on `K`) by an integral over a unipotent group that converges
  absolutely for the real part of the parameter in a certain chamber. For irreducible
  representations Arthur records that the operator continues analytically to a meromorphic
  function of the parameter, citing Harish-Chandra, Knapp–Stein and Shahidi. In §3,
  printed p. 37, for a real group, a maximal parabolic and a square-integrable inducing
  representation, the matrix coefficients of the operator restricted to a finite set of
  `K`-types are linear combinations of quotients of products of Γ-functions of the form
  (3.7), by a result of Wallach.

## Remarks

- The coordinates of `N_σ` are the entries of the blocks `(σ j, σ i)` of the block shape
  `σB`, one for each `(i, j) ∈ inv(σ)`, so the condition `Re(s_i - s_j) > c` on `inv(σ)` is the `GL_N` form of
  Arthur's chamber of convergence, moved by a constant that depends on the exponents of
  the blocks.
- A presentation in the sense of the module `Basic` uses one entire denominator for all
  `K`-types at once. The sources above give the meromorphic continuation, and the form of
  the matrix coefficients on each finite set of `K`-types; the existence of one
  denominator serving all `K`-types is part of what this statement asserts.
- This module states the existence and does not prove it.
