# The Hilbert space completion of a positive definite Hermitian form

Module: `Langlands.Analysis.FormCompletion`.

A complex vector space `V` with a positive definite Hermitian form `c` (an
`InnerProductSpace.Core ℂ V`) is a pre-Hilbert space; its completion is a Hilbert space in
which `V` is dense. The module packages this construction so that `V` itself keeps no norm or
topology: the norm, inner product and uniform structure of `c` on `V` are the non-instance
abbreviations `coreNormed c`, `coreInner c` and `coreUniform c`, used only to define the
completion. This is the first step of Harish-Chandra's construction of a unitary globalization
of an infinitesimally unitary `(𝔤, K)`-module (N. R. Wallach, *Real Reductive Groups I*,
Academic Press, 1988, 6.A.4): the Hilbert space of the globalization is the completion of the
module for its invariant form.

## Definitions and results

- `Completion c`: the completion of `V` for the norm of `c` (Mathlib's
  `UniformSpace.Completion`), with its instances of complex inner product space and of complete
  space.
- `embed c : V →ₗ[ℂ] Completion c`: the canonical map (`embed_apply`).
- `inner_embed`: `⟪embed c x, embed c y⟫ = c.inner x y`; `norm_embed_sq`:
  `‖embed c x‖² = re (c.inner x x)`.
- `denseRange_embed`: the image of `V` is dense; `embed_injective`: `embed c` is injective,
  since `c` is definite.

For a group `K`, a representation `ρ : Representation ℂ K V` and an invariant positive
definite form `b : InvariantPositiveForm ρ` (the type of the module
`Langlands.Representation.Unitary.Basic`):

- `norm_embed_action`: `‖embed (ρ k x)‖ = ‖embed x‖`.
- `extendAction b k`: the continuous linear extension of `ρ k` to the completion, obtained
  from Mathlib's `LinearMap.extendOfNorm` (the operator `embed ∘ ρ k` is bounded on the dense
  image of `V`); `extendAction_embed` and `norm_extendAction` (it is isometric).
- `extendRep b : K →* (Completion →L[ℂ] Completion)`: these operators form a representation
  (`extendRep_apply`, `extendRep_embed`, `norm_extendRep`); multiplicativity holds on the dense
  image of `V` and extends by continuity.
- `inner_extendRep`: the extended operators preserve the inner product; on the dense image of
  `V` this is the invariance of `b` (via `inner_embed`), and both sides are continuous. So
  `extendRep b` is a unitary representation.

## Continuity

- `continuous_extendRep`: if `K` carries a topology and every orbit map
  `k ↦ embed (ρ k x)`, `x ∈ V`, is continuous, then `(k, u) ↦ extendRep b k u` is jointly
  continuous. Proof: write `π = extendRep b`; given `(k₀, u₀)` and `ε`, choose `x ∈ V` with
  `‖u₀ − embed x‖ < ε/4` and split
  `π(k)u − π(k₀)u₀ = π(k)(u − embed x) + (embed (ρ k x) − embed (ρ k₀ x)) + π(k₀)(embed x − u₀)`;
  the outer terms are controlled by unitarity, the middle one by continuity of the orbit map
  of `x`.
- `continuous_orbit_of_isFiniteVector`: if `x` is a `K`-finite vector (the span of its orbit
  is finite-dimensional, `Langlands.FiniteVectors.IsFiniteVector`) whose scalar coefficients
  `k ↦ ℓ (ρ k x)` are continuous for all linear `ℓ : V → ℂ`, then `k ↦ j (ρ k x)` is continuous
  for every linear map `j` into a topological vector space. Proof: write
  `ρ k x = ∑ᵢ βᵢ(ρ k x) eᵢ` in a basis `(eᵢ)` of the orbit span, extend the coordinate
  functionals `βᵢ` to linear functionals on `V` (`LinearMap.exists_extend`), and apply `j`.

Together, for the `K`-module underlying a `(𝔤, K)`-module, whose vectors are `K`-finite and
whose scalar coefficients are continuous, these give a jointly continuous unitary
representation of `K` on the completion.

## Derivatives of orbits

- `hasDerivAt_orbit_of_isFiniteVector`: let `x` be `K`-finite and `γ : ℝ → K` a curve. If
  every scalar coefficient `s ↦ ℓ (ρ (γ s) x)` has derivative `ℓ w` at `t`, then
  `s ↦ j (ρ (γ s) x)` has derivative `j w` at `t` for every linear map `j` into a normed
  space. Proof: the orbit of `x` and the vector `w` lie in a finite-dimensional subspace `S`.
  Choose a basis `B` of `S` and linear functionals `gᵢ` on `V` extending the coordinates. Then
  `j y = ∑ᵢ gᵢ(y) j(Bᵢ)` on `S`, and each coordinate `s ↦ gᵢ (ρ (γ s) x)` has derivative
  `gᵢ w` by hypothesis.
