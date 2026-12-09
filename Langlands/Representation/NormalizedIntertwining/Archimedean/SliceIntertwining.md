# The slices of the intertwining integrals

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.SliceIntertwining`.
Notation: `w = weylRepresentative F B σ`, `n(x) = inversionRadical F B σ x` the point of `N_σ`
with coordinates `x`, `w' = weylRepresentative F (σB) σ⁻¹`, `n'(y)` the point of `N_{σ⁻¹}` for
the shape `σB`, `ι`, `ι'` the Levi embeddings of `B` and `σB`, `σ m = permutedLevi B σ m`. All
integrals over coordinates are for the product of an additive Haar measure `μ` of `F`.

- `integral_comp_eq_of_lintegral`: for a measure `ξ`, measurable maps `p`, `q` and a constant
  `c ≥ 0`, if `∫⁻ f(p(x)) dξ = c ∫⁻ f(q(x)) dξ` for every measurable `f ≥ 0`, then
  `∫ Φ(p(x)) dξ = c ∫ Φ(q(x)) dξ` for every strongly measurable complex `Φ`: the image measures
  satisfy `p_* ξ = c · q_* ξ`.
- `integral_inversionRadical_levi`: for every shape `A`, permutation `τ` of its blocks, Levi
  element `m` of `A` and continuous `φ`,
  `∫_x φ(w⁻¹ n(x) ι'(τ m) h) dx = forwardScale A τ m · ∫_x φ(ι(m) w⁻¹ n(x) h) dx`. Since
  `ι'(τ m) = w ι(m) w⁻¹`, this is the lower-integral identity `lintegral_forward_conj` (module
  `WeylCovariantExchange`) in Bochner form.
- `forwardScale_pos`: the scaling factor is positive.
- `slice_intertwining_forward`: if `A` is the intertwining integral of `σ` at `s`
  (`IsIntertwiningIntegral`), then for `f ∈ I(π, s)`,
  `slice σB (σ s) (A f) h (σ m) = ∫_x slice B s f (w⁻¹ n(x) h) m dx`.
  Both sides are integrals of `f`; the identity is the change of variables above together with
  `χ^{σB}_{σ s}(σ m) = forwardScale(m) χ_s(m)` (`inducingCharacter_permutedLevi_eq`, module
  `AdjointCharacters`).
- `slice_intertwining_reverse`: if `A'` is the intertwining integral of `σ⁻¹` for the shape `σB`
  at `σ s₀`, then for `g ∈ I(σπ, σ s₀)` the slice of `A' g` for the shape `B` satisfies
  `slice B s₀ (A' g) h m = ∫_y slice σB (σ s₀) g (w'⁻¹ n'(y) h) (σ m) dy`, using
  `ι(m) = w' ι'(σ m) w'⁻¹` (`reverseWeyl_conj_permutedLevi`) and `forwardScale_reverse_mul`.

## Mathematical content

The value of `A f` at `h`, read on the Levi, is the integral over `N_σ` of the values of `f` at
the points `w⁻¹ n h`; the factor `forwardScale` from moving the Levi element across `N_σ` is
absorbed by the change from `δ_P^{1/2}` to `δ_{P'}^{1/2}` in the inducing characters.
