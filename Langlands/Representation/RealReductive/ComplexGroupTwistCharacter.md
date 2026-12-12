# The centre of `U(𝔤𝔩_n(ℂ))` under `X ↦ -K Xᵀ K`

Module: `Langlands.Representation.RealReductive.ComplexGroupTwistCharacter`, namespace
`Langlands.RealReductive.ComplexGroupGK`.

## Definitions

* `negTransposeLie n`: `X ↦ -Xᵀ`, a Lie algebra automorphism of `𝔤𝔩_n(ℂ)`.
* `conjLie K hK`: `X ↦ K X K` for `K² = 1`.
* `twistLie K hK = conjLie K hK ∘ negTransposeLie n`: `X ↦ -K Xᵀ K` (`twistLie_apply`).
* `envCenter ψ hψ z`: the image of a central element `z` under the map of enveloping algebras
  induced by a surjective Lie endomorphism `ψ` (`envMap_mem_center_of_bijective`).

## Results

* `upperCharacter_negTranspose`: `χ_μ(U(-ᵀ) z) = χ_{-w₀μ}(z)`, where `χ_μ` is
  `VermaShifted.upperCharacter n μ` and `(-w₀μ)_i = -μ_{n-1-i}`.
  * The generator of the Library's module `upperAction n μ` is a highest weight vector of
    weight `μ`. For the action composed with `-ᵀ`, it is a lowest weight vector of weight `-μ`.
  * `VermaShifted.character_action` and `upperCharacter_action` then compute the central
    character in both ways. The generator is nonzero (`VermaPBW.gen_ne_zero`).
* `envMap_conjLie`: conjugation by `K`, `K² = 1`, fixes the centre. Indeed `K = 1 - 2e` with
  `e = (1 - K)/2` idempotent, so the Library's `ComplexGenericLarge.envMap_conjLieB_idempotent`
  applies with `c = -1`.
* `upperCharacter_twist`: for `K² = 1`, `χ_μ(U(ψ_K) z) = χ_{-w₀μ}(z)`.

## Provenance

That the contragredient of the representation of highest weight `μ` has highest weight `-w₀μ`
is standard. The computation through lower Verma modules is derived.
