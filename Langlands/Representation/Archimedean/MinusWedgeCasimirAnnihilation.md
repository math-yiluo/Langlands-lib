# `Ω_𝔨 + Z` acts by zero on `Λ^q 𝔭⁻`: the proof

Lean module: `Langlands.Representation.Archimedean.MinusWedgeCasimirAnnihilation`. It proves
`Langlands.Archimedean.minusWedgeCasimirAnnihilation : MinusWedgeCasimirAnnihilationStatement`
(statement and notation in `MinusWedgeCasimirAnnihilationStatement.md`). It uses only the
symmetry `hsym` and the `𝔤`-invariance `hinv` of the Casimir data.

## Notation

`G` is a Hermitian grading of a pair `(𝔤, K)`, with projections `pr₊`, `pr₀`, `pr₋` onto
`𝔭⁺`, `𝔨`, `𝔭⁻`. For the family `(aᵢ, bᵢ)` write `Aᵢ = pr₀(aᵢ)`, `Bᵢ = pr₀(bᵢ)`,
`Xᵢ = pr₊(aᵢ)`, `Uᵢ = pr₋(bᵢ)` and `Z = Σᵢ [Xᵢ, Uᵢ]`. The statement says that for every
alternating map `f : (𝔭⁻)^q → M` and every `Y = (Y₁, …, Y_q)`,

`Σᵢ Σ_j Σ_l f(Y with Y_j ↦ [Bᵢ, Y_j], then slot l ↦ [Aᵢ, ·]) + Σ_j f(Y with Y_j ↦ [Z, Y_j]) = 0`.

## Tensor identities through bilinear maps

The hypotheses are equalities in `𝔤 ⊗ 𝔤`. They are used through bilinear maps
`γ : 𝔤 × 𝔤 → N`, applying `TensorProduct.lift γ`:

- `sum_bilin_eq_of_tensor_symm`: `Σᵢ γ(aᵢ, bᵢ) = Σᵢ γ(bᵢ, aᵢ)`, from `hsym`;
- `sum_bilin_lie_add_eq_zero`: `Σᵢ (γ([x, aᵢ], bᵢ) + γ(aᵢ, [x, bᵢ])) = 0`, from `hinv`.

`lieBracketBilin` is the bracket of `𝔤` as a bilinear map.

## Facts about the grading

From the formulas for the projections as polynomials in `ad H₀`: `pr₀ = id` on `𝔨`, `pr₀ = 0`
on `𝔭⁻`, `pr₋ = id` on `𝔭⁻`, `pr₋ = 0` on `𝔨`, and `pr₊ + pr₀ + pr₋ = id`
(`projZero_of_mem_kAlgebra`, …, `projPlus_add_projZero_add_projMinus`). Since eigenvalues
add under brackets and `𝔭⁻` is abelian, for `Y ∈ 𝔭⁻` and `X ∈ 𝔤`:

- `pr₀ [Y, X] = [Y, pr₊ X]` (`projZero_lie_of_mem_minus`);
- `pr₋ [Y, X] = [Y, pr₀ X]` (`projMinus_lie_of_mem_minus`).

`minusProj` is `pr₋` with values in `𝔭⁻`, and `minusProj_lie_kFamily` identifies
`pr₋ [Aᵢ, Y]` with the action `minusBracket` of `Aᵢ` on `Y ∈ 𝔭⁻`.

## The key identity

`sum_bilin_lie_projPlus_eq`: for `Y ∈ 𝔭⁻` and every bilinear `γ`,

`Σᵢ γ([Y, Xᵢ], Uᵢ) = Σᵢ γ(Aᵢ, [Bᵢ, Y])`.

Proof: apply `sum_bilin_lie_add_eq_zero` with `x = Y` to the bilinear map
`(u, v) ↦ γ(pr₀ u, pr₋ v)` and rewrite with the two bracket formulas above. This is the
component in `𝔨 ⊗ 𝔭⁻` of the invariance identity at `Y`.

## Terms acting on one slot

`sum_lie_projZero_lie_add_casimirBracket`: for `Y ∈ 𝔭⁻`,
`Σᵢ [Aᵢ, [Bᵢ, Y]] + [Z, Y] = 0`. Take `γ` the bracket in the key identity:
`Σᵢ [Aᵢ, [Bᵢ, Y]] = Σᵢ [[Y, Xᵢ], Uᵢ]`. By the Jacobi identity (`lie_lie`) and
`[Y, Uᵢ] = 0`, `[[Y, Xᵢ], Uᵢ] = [Y, [Xᵢ, Uᵢ]]`, so the sum is `[Y, Z] = −[Z, Y]`.

## Terms acting on two slots

For `j ≠ l`, `slotPairForm f Y hjl` is the bilinear map
`(u, v) ↦ f(Y with slot j ↦ pr₋ u and slot l ↦ pr₋ v)` on `𝔤`. It vanishes on the diagonal
(`slotPairForm_self`, since `f` is alternating), hence is antisymmetric
(`slotPairForm_antisymm`, by polarization).

`sum_cross_eq_zero`: for `j ≠ l`,
`Σᵢ f(Y with slot j ↦ [Bᵢ, Y_j] and slot l ↦ [Aᵢ, Y_l]) = 0`. With `β = slotPairForm f Y hjl`,
`y = Y_j` and `y' = Y_l`, the sum is `T = Σᵢ β([Bᵢ, y], [Aᵢ, y'])`, and:

1. by `hsym`, applied to `(u, v) ↦ β([pr₀ v, y], [pr₀ u, y'])`,
   `T = Σᵢ β([Aᵢ, y], [Bᵢ, y'])`;
2. by the key identity, applied at `y'` to `(u, v) ↦ β([u, y], v)` and at `y` to
   `(u, v) ↦ β([u, y'], v)`, the right side of 1 is `Σᵢ β([[y', Xᵢ], y], Uᵢ)` and
   `Σᵢ β([Aᵢ, y'], [Bᵢ, y])` is `Σᵢ β([[y, Xᵢ], y'], Uᵢ)`. These agree, since
   `[[y', X], y] = [[y, X], y']` by the Jacobi identity and `[y, y'] = 0`
   (`lie_lie_comm_of_lie_eq_zero`);
3. by antisymmetry of `β`, `Σᵢ β([Aᵢ, y'], [Bᵢ, y]) = −T`.

So `T = −T`, hence `2T = 0` and `T = 0` over `ℂ`.

## The theorem

`minusWedgeCasimirAnnihilation`: after unfolding `argumentDerivation`, exchange the sums over
`i` and over the slot `j` of the first derivation and prove the sum for each `j` is zero.
For each `i`, the inner sum over the slot `l` of the second derivation splits into the term
`l = j` and the terms `l ≠ j` (`hsplit`). The terms `l = j`, together with the `Z` term,
give `f` applied with slot `j` replaced by `Σᵢ [Aᵢ, [Bᵢ, Y_j]] + [Z, Y_j] = 0`. Here `f` is
linear in slot `j`, so this vanishes by the one-slot identity (`hdiag`). The terms `l ≠ j`
vanish by `sum_cross_eq_zero` after exchanging the sums over `i` and `l`.
