# Bracket invariance of invariant pairings and their intertwining operators

The module `Langlands.Endoscopy.LieKernel.PairingCentroid` concerns a connected reductive
group `G` over a nonarchimedean local field `F` of characteristic zero, the Lie algebra
`Space G` and the invariant pairings `Pairing G` (symmetric nondegenerate bilinear forms
invariant under the adjoint action of the rational points `G(F)`).

## Characters

- By `eq_zero_of_character`, if a nontrivial unitary additive character `ψ` satisfies
  `ψ(s a) = 1` for every `s ∈ F`, then `a = 0`.
- By `eq_of_character`, if `ψ(s a) = ψ(s b)` for every `s`, then `a = b`.

## Twisting by an intertwining operator

Let `B, B'` be invariant pairings, `ψ, ψ'` unitary additive characters and
`τ : Space G ≃ₗ[F] Space G` a linear automorphism with
`ψ'(B'(v, w)) = ψ(B(v, τ w))` for all `v, w`.

- `twistForm B τ` is the bilinear form `(v, w) ↦ B(v, τ w)` (`twistForm_apply`).
- `twistForm_symm`, `twistForm_invariant` and `twistForm_nondegenerate` show it is symmetric,
  `G(F)`-invariant and nondegenerate. Symmetry and invariance follow from those of `B'`.
  Applying the hypothesis to `s • v` gives `ψ(s B(v, τ w)) = ψ'(s B'(v, w))`, and
  `eq_of_character` identifies the scalars. Nondegeneracy comes from that of `B` and the
  invertibility of `τ`.
- `twist hτ : Pairing G` packages these facts and `twist_form` records its form.
- `form_apply_comm` gives `B(τ v, w) = B(v, τ w)`, i.e. `τ` is self-adjoint for `B`.
- `halfPhase_twist` gives `ψ'(B'(v, v)/2) = ψ(B(v, τ v)/2)`, so the half phases of `B'` with
  `ψ'` and of the twisted form with `ψ` agree.

## Bracket invariance

- `exp_nhds` shows that some open neighbourhood of `0` in `Space G` consists of vectors with a
  unique exponential in `G(F)`. It is read off from the existence of the ambient
  exponential, `ambientExponentialExists`.
- By `exists_curve`, for every `V` there are `c ≠ 0` and a family `h s ∈ G(F)` that is an
  exponential of `s • (c • V)` for `s` near `0` and also at `s = 1`.
- `form_skew` gives the infinitesimal invariance formula
  `B([V, v], w) = -B(v, [V, w])` for all `V, v, w`. The proof differentiates the identity
  `B(h(s) v, h(s) w) = B(v, w)` at `s = 0` along the family of `exists_curve`
  (`OrbitMeasuresProof.adjoint_slope`, `OrbitMeasuresProof.form_slope`), which gives the
  identity for `c • V`, and divides by `c`.

## The intertwining operator lies in the centroid

- `map_lie_right` gives `τ [u, w] = [u, τ w]`. Both `B` and the twisted pairing `twist hτ` are
  bracket invariant by `form_skew`. Comparing the two identities gives
  `B(v, τ [u, w] - [u, τ w]) = 0` for all `v`, and `B` is nondegenerate.
- `map_lie_left` gives `τ [u, w] = [τ u, w]`, by skew-symmetry of the bracket.
- `mem_cartan` shows that `τ` maps the centralizer `Cartan G x` of every `x` into itself.
- `apply_mem_cartan` gives `τ x ∈ Cartan G x`.
