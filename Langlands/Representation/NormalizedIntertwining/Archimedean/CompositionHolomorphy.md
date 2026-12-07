# Holomorphy of composite chart numerators

A meromorphic family (`MeromorphicFamily`) of maps between block inductions
has chart numerators `L(t)`. These are linear maps on the compact picture
`CompactChart F B` of functions on `K × M`, and they are entire in `t` at each
input and each point. Composing two families needs the composite
`t ↦ L₁(α t) (L₂(t) ψ)` to be entire at each point, where `α` is entire. That
does not follow from the pointwise holomorphy of `L₁` and `L₂`, because the
input `L₂(t) ψ` of `L₁` moves with `t`.

This module proves the holomorphy when `ψ` is the compact picture of a
`K`-finite function. It assumes two hypotheses from
`Langlands.Representation.NormalizedIntertwining.Archimedean.PresentationCompositionInputs`:

- `CompactPictureParameterIndependenceFor F`: the compact pictures of the
  `K`-finite functions of `I(π, s)` and `I(π, t)` form the same space.
- `InducedAdmissibilityFor F`: block inductions of admissible blocks are
  admissible `(𝔤, K)`-modules.

The key step is that `L₂(t) ψ` stays in one finite-dimensional space for all
`t`.

## Results

- `exists_intertwiner_of_isFiniteVector`: a finite vector `w` of a group
  representation `ρ` on `V` has the following data. There is a matrix
  representation `τ : G →* M_d(ℂ)` and a linear map `T : ℂ^d → V` with
  `T(τ(k) x) = ρ(k) T(x)` and `T(x₀) = w` for some `x₀`. The matrix
  coefficients are `τ(k)_{ij} = λ_i(ρ(k) v_j)` for vectors `v_j` and linear
  functionals `λ_i`. The proof takes a basis `v_j` of the span of the orbit
  of `w` and coordinate functionals `λ_i` extended to `V`.
- `differentiable_apply_of_mem_finiteDimensional`: suppose `v(t)` stays in a
  finite-dimensional space `V` on which a family of functionals `e_i`
  separates points, each `e_i(v(t))` is differentiable, and `t ↦ L(t) w` is
  differentiable for each `w ∈ V`. Then `t ↦ L(t)(v(t))` is differentiable.
  Each coordinate functional of a basis of `V` is a finite combination of
  the `e_i` on `V` (`Langlands.Archimedean.exists_sum_of_separating`). Hence
  `L(t)(v(t)) = ∑_c (∑_i a_{ci} e_{p(c,i)}(v(t))) L(t) b_c`.
- `compactRestriction_inducedRep_apply`: the compact picture of the right
  translate of `f` by `k` is `(k', m) ↦ cr(f)(k' k, m)`.
- `chartEval k m`: evaluation of a function on `K × M` at `(k, m)`, as a
  linear functional.
- `flatTransport hB π s t`: the linear map from the `K`-finite functions of
  `I(π, s)` to those of `I(π, t)` that keeps the compact picture
  (`compactRestriction_flatTransport`). It is built from
  `compactRestrictionEquivRange` (`CompactRestriction`) and the equality of
  ranges given by the hypothesis. It commutes with the action of `K`
  (`flatTransport_inducedRep`), by injectivity of the compact picture and the
  previous formula.
- `exists_finiteDimensional_compactRestriction_family`: let `T(t)` be maps
  of `(𝔤, K)`-modules from `I(π, θ t)` to `I(π', θ' t)` with admissible blocks
  `π'`. Then for a fixed `K`-finite `f₀ ∈ I(π, s₀)` there is one
  finite-dimensional space `V` containing the compact picture of `T(t) f` for
  every `t` and every `f ∈ I(π, θ t)` with the compact picture of `f₀`.
- `differentiable_chartNumerator_comp`: for presentations `P₂` (from `π` to
  `π'`, admissible) and `P₁` (from `π'` to `π''`), an entire `α`, and `ψ` the
  compact picture of a `K`-finite function, the map
  `t ↦ P₁.chartNumerator (α t) (P₂.chartNumerator t ψ) k m` is entire.

## Proof of the finite-dimensionality

Apply `exists_intertwiner_of_isFiniteVector` to `f₀` in the `K`-representation
of `I(π, s₀)`. This gives `τ`, `E : ℂ^d → I(π, s₀)` and `x₀`. The coefficients
of `τ` are continuous because `K`-finite functions have continuous orbit maps
(`kFiniteRep_continuous`). For each `t`, the map

`G_t = flatTransport(θ' t → 0) ∘ T(t) ∘ flatTransport(s₀ → θ t) ∘ E`

is `K`-equivariant from `(ℂ^d, τ)` to `I(π', 0)`. So it lies in the space
`gkIntertwiners (inducedRep π' 0) d τ`, which is finite-dimensional by
`InducedAdmissibilityFor F`. Let `V` be the image of that space under
`G ↦ cr(G x₀)`. A function `f ∈ I(π, θ t)` with the compact picture of `f₀`
equals `flatTransport(s₀ → θ t) f₀`, by injectivity of the compact picture
(`compactRestriction_injective`). So `cr(T(t) f) = cr(G_t x₀) ∈ V`.

## Proof of the holomorphy

Write `ψ = cr(f₀)`. For each `t`, the presentation `P₂` gives
`P₂.chartNumerator t ψ = cr(P₂.num t f)` for the `f ∈ I(π, θ t)` with
`cr(f) = ψ`, which exists by parameter independence. That value lies in the
finite-dimensional space `V` above. The point evaluations `chartEval` separate
the points of `V`, and `t ↦ P₂.chartNumerator t ψ k' m'` is entire for each
point. Also `t ↦ P₁.chartNumerator (α t) w k m` is entire for each `w`. Then
`differentiable_apply_of_mem_finiteDimensional` gives the claim.
