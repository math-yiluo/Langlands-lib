# Operators between images from factorizations through them

Module `Langlands.Representation.NormalizedIntertwining.EmbeddedImageFactorization`.

Let `R : I(π_a) → I(π₁)`, `R' : I(π_a) → I(π₂)` and `Y : I(π₁) → I(π₂)` present operators with
`R' = Y ∘ R` (cleared), and let `R` and `R'` factor through their images. This module produces the
operator `M` between the images that `Y` induces, in the form required by `embeddedImage_transfer`
(module `EmbeddedImageTransfer`). The statements hold for any block shapes.

In the proof of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)* (1989), §I.8, Lemma (ii)
(claim (4), operator `N2`, p. 637) this is the merge step: a member `δ[b+1]` placed just before
`J(δ, a, b)` is exchanged with it, and the image is `J(δ, a, b+1)`. In terms of permutations of the
members, `y ∘ R = R'`, where `R` reverses the members `δ[b], …, δ[a]`, `R'` reverses
`δ[b+1], …, δ[a]`, and `y` moves `δ[b+1]` past `δ[a], …, δ[b]` (module `SegmentRunMergeGeneric`).

## Results

- `exists_intertwining_factor`: if `D₁ : ρ → σ₁` is a surjective intertwining map and
  `ker D₁ ⊆ ker D₂` for an intertwining map `D₂ : ρ → σ₂`, then `D₂ = L ∘ D₁` for an
  intertwining map `L : σ₁ → σ₂`. It is the map induced on `ρ / ker D₁ ≅ σ₁`.
- `constantChartFamily`: a family of intertwining maps `M(t) : I(J₁, μ₁(t)) → I(J₂, μ₂(t))`
  that acts on restrictions to `K` by one linear map `m` is a rational family
  (`RationalFamily`) with denominator `1` and chart numerator `m`. Its value at `t` is
  `M(t)` (`constantChartFamily_value`).
- `exists_family_of_factorizations`: let `R : I(π_a) → I(π₁)`, `R' : I(π_a) → I(π₂)` and
  `Y : I(π₁) → I(π₂)` be rational families with the cleared composition
  `den_{R'} · Y ∘ R = den_R den_Y · R'`. Suppose that for every `t`,
  `R(t) = den_R(t) · E₁(t) ∘ D₁(t)` and `R'(t) = den_{R'}(t) · E₂(t) ∘ D₂(t)`. Here
  `D_k(t) : I(π_a) → I(J_k)` are surjective and `E_k(t) : I(J_k) → I(π_k)`, all with constant
  compact-chart maps, and `E₂(t)` is injective. Then there is a rational family
  `M : I(J₁) → I(J₂)`, regular at every `t` with surjective values, such that
  `den_Y(t) · E₂(t) ∘ M(t) = Y(t) ∘ E₁(t)` for every `t`. This is the hypothesis of
  `embeddedImage_transfer` with `a = b = 1`.

## Proof of `exists_family_of_factorizations`

Where `den_R(t)` and `den_{R'}(t)` are both nonzero, the composition and the two
factorizations give `Y(t) ∘ E₁(t) ∘ D₁(t) = den_Y(t) · E₂(t) ∘ D₂(t)`. This set is open.
It is nonempty: otherwise `den_R` would vanish on the open set where `den_{R'} ≠ 0`, hence
everywhere by the identity theorem. On restrictions to `K` both sides are entire families
in `t`, so the identity holds at every `t`.

At a parameter where `den_Y ≠ 0` the identity and the injectivity of `E₂` show that the
chart map `d₁` of `D₁` vanishes only where `d₂` does, on restrictions of sections. The
restrictions to `K` do not depend on the parameter (`chartRange`), so `ker D₁(t) ⊆ ker D₂(t)`
at every `t`. Then `exists_intertwining_factor` gives `M(t)` with `M(t) ∘ D₁(t) = D₂(t)`, and
`M(t)` is surjective because `D₂(t)` is. The linear map `d₁(φ) ↦ d₂(φ)` on chart vectors,
extended linearly to the whole chart space (`LinearMap.exists_extend`), is a chart map of
every `M(t)`. Finally `den_Y ∘ E₂ ∘ M = Y ∘ E₁` holds on every `D₁(t) f`, and `D₁(t)` is
surjective.
