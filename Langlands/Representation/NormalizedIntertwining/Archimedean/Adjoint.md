# Adjoints of the archimedean normalized intertwining operators

## Statement

`AdjointStatement` is the conjunction of `AdjointFor ℝ realParameterSystem` and
`AdjointFor ℂ complexParameterSystem`. For `F = ℝ` or `ℂ` with its parameter system `S`,
`AdjointFor F S` says the following.

Let `a ∈ Fˣ` and let `π_1, …, π_m` be irreducible admissible blocks of a block shape `B` of
`N`, with positive definite `K`-invariant Hermitian forms `h_i` on their `(𝔤, K)`-modules
(the Library's `InvariantPositiveForm`) for which every real direction `X ∈ 𝔤𝔩_{N_i}(F)` is
skew: `h_i(X v, w) + h_i(v, X w) = 0`. Such forms exist exactly when the blocks are
unitarizable in the sense of `S.IsUnitarizable` (by definition, the Library's
`IsRealUnitarizableGKModule` or `IsComplexUnitarizableGKModule` asserts the existence of such
a form); the statement names the forms because it uses them. Let `σ ∈ S_m`.

The function `kFiniteProduct π v : m ↦ ∏_i v_i(m_i)` on the block Levi `M` realizes the pure
tensor `v_1 ⊗ ⋯ ⊗ v_m` of `K`-finite vectors, and `kFiniteLeviProduct π`, the span of these
functions, realizes the algebraic tensor product of the `(𝔤, K)`-modules of the blocks. Let
`H₀` and `H` be sesquilinear forms (conjugate-linear in the first variable) on the functions
on the Levis of `B` and of `σB` with

`H₀(⊗_i v_i, ⊗_i w_i) = ∏_i h_i(v_i, w_i)` and `H(⊗_i v_i, ⊗_i w_i) = ∏_i h_{σ⁻¹ i}(v_i, w_i)`,

so that `H` is the form `⊗_i h_i` for the blocks `σπ`. Let `μ` be a Haar measure on
`K = O(N)` or `U(N)` (on its Borel sets). Let `A` be a value of `N(σ, π, ·)` at `s` and `A'`
a value of `N(σ⁻¹, σπ, ·)` at `-σs̄`, the parameter with coordinate `i` equal to
`-conj(s_{σ⁻¹ i})`, both for the additive character `ψ_a` (`IsNormalizedValue S a`). Then for
every `K`-finite `f ∈ I(π, s)` and every `K`-finite `g ∈ I(σπ, -σs̄)` whose values on `K`
lie in the algebraic tensor products,

`∫_K H(g(k), (A f)(k)) dμ(k) = ∫_K H₀((A' g)(k), f(k)) dμ(k)`.

Here the value `f(k)` of a function on `GL_N(F)` is its slice at `k` (`slice`), the function
`m ↦ χ_s(m)⁻¹ f(m k)` on the Levi with `χ_s(m) = ∏_i |det m_i|^{s_i} δ_P(m)^{1/2}`, and `A' g` is read as an element of `I(π, -s̄)` through
its slices for the shape `B`. The precise membership hypotheses are that the slices of
`f`, `A' g` (for `B`) and of `A f`, `g` (for `σB`) at every `k ∈ K` lie in
`kFiniteLeviProduct`. So the right side is the pairing of `A' g ∈ I(π, -s̄)` with
`f ∈ I(π, s)` for the form `⊗_i h_i`, and the left side the pairing of `g` with `A f`.

The blocks, slices, presentations and values, and the operators `N(σ, π, s)` are those of
the modules `Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`,
`Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor` and
`Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, property (4), printed pp. 607–608. The printed formula on p. 607 carries
  a contragredient mark on the reverse inducing representation and a conjugation bar
  on the parameter. The identity above uses the Hermitian pairing and the reverse
  operator `N(σ⁻¹, σπ, -σs̄)` at points where both normalized values are defined.
  On each block an invariant positive form identifies a vector `v` with the dual
  functional `h_i(v, ·)` antilinearly. Thus the conjugate of `I(σπ, -σs̄)` identifies
  with `I(σπ̃, -σs)`, the induction in the corresponding bilinear pairing.
  MW call (4) immediate on p. 608 and use the adjoint identity to construct a
  sesquilinear form in §II.3, printed p. 647.

## Remarks

- `I(π, -s̄)` and `I(π, s)` are in duality by `(f', f) ↦ ∫_K H₀(f'(k), f(k)) dk`: the
  product of the twist `|det|^{s}` with the conjugate of `|det|^{-s̄}` is trivial, and the
  two half-moduli multiply to `δ_P`, so the integrand is the restriction to `K` of a
  function on `P \ G` of the right covariance. The statement is MW's (4) for these
  pairings.
- The forms `H₀` and `H` are only prescribed on the algebraic tensor products, and the
  membership hypotheses confine the integrands to the values where they are prescribed.
  For a `K`-finite `f`, the right translates by `K_M = K ∩ M` of its slice at `k` are the
  slices at `k` of right translates of `f` by `k⁻¹ K_M k`, so the slice is `K_M`-finite;
  a `K_M`-finite element of the span of products of block functions lies in
  `kFiniteLeviProduct`.
- The normalization of `μ` multiplies both sides by the same constant.
- This module states the property and does not prove it.
