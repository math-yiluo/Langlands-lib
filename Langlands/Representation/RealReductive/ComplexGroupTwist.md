# The twist of a unitary representation of `GL_n(ℂ)` by `θ(g) = σ(g)⁻¹`

Module: `Langlands.Representation.RealReductive.ComplexGroupTwist`, namespace
`Langlands.RealReductive.ComplexGroupGK`.

Let `σ(X) = J X* J` be an algebra involution of `Unit → M_n(ℂ)`, with `J* = J`; then `J² = 1`
(the Library's `signatureForm_mul_self`). Let `θ = σ.inverseUnits`, `θ(g) = σ(g)⁻¹`.

## Results

* `hasDerivAt_inv_entry`: suppose `M(0) = 1`, `M(t)` is invertible, and the entries of `M` have
  derivatives `X` at `0`. Then the entries of `M(t)⁻¹` have derivatives `-X` at `0`.
  * Continuity of the inverse at `1` (`continuousAt_matrix_inv`).
  * The identity `M(t)⁻¹ - 1 = -M(t)⁻¹ (M(t) - 1)`.
* `twistHarris J hJ2`: the automorphism `(A, B) ↦ (-J Bᵀ J, -Jᵀ Aᵀ Jᵀ)` of
  `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)`. It exchanges the factors through `twistLie`
  (`twistHarris_blockHom_false`, `twistHarris_blockHom_true`).
* `twistHarris_complexification`: `twistHarris (X, X̄) = (-σX, -σX‾)`. Here `J̄ = Jᵀ` because
  `J* = J` (`map_conj_of_star_eq`).
* `matrixOf_inverseUnits`, `matrixOf_inv`, `isUnit_det_matrixOf`: matrices of `θ(g)` and `g⁻¹`.
* `isComplexTangent_inverseUnits`: if `c` is tangent to `X`, then `θ ∘ c` is tangent to `-σX`.
* `inverseUnits_mem_compact`: `θ` preserves `U(n)`, since `θ(u) = J u J` for unitary `u`.
* `complexFinite_twist`: the `U(n)`-finite vectors of `P ∘ θ` are those of `P`.
* `twistLieAction`, `twistRep`: `P ∘ θ` as a `ComplexGroupRepresentation`. Its Lie algebra
  action is `P.lie ∘ twistHarris`, transported to the same space of `U(n)`-finite vectors. The
  derivative condition follows from `isComplexTangent_inverseUnits` and
  `twistHarris_complexification`.

## Provenance

The differential of `θ` is `X ↦ -σ(X)`. The construction is derived.
