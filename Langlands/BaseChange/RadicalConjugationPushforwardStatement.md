# Statement: Haar measure under the commutator map of a block unipotent radical

Module `Langlands.BaseChange.RadicalConjugationPushforwardStatement`. It states
`RadicalConjugationPushforwardStatement.{v}`, proves its case of at most two blocks
(`radicalConjugationPushforward_of_length_le_two`), and does not prove the general case.

## Source

This is the change of variables in the descent of orbital integrals from `GL_n` to a Levi
subgroup: for `x` in the Levi `M` with `D_{G/M}(x) ≠ 0`, the map `u ↦ x⁻¹ u⁻¹ x u` is a
bijection of the unipotent radical `U` onto itself with constant Jacobian. Henniart–Lemaire,
*Changement de base et induction automorphe pour GL_n en caractéristique non nulle*, Mém.
SMF 124 (2011), II.4.5, formula (1), printed p. 86 (source ID
`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`), states the
descent formula `Λ^G_σ(φ, δ) = |D_{G/M,σ}(δ)|_F^{-1/2} Λ^M_σ(φ_{P,σ}, δ)`; the statement here is
the measure identity behind its untwisted case `σ = 1`.

## The statement

Let `E` be a nonarchimedean local field (universe `v`), `B` a block shape of `n`,
`U = B.unipotentSubgroup E` the block upper unipotent radical with a Borel measurable structure
and a Haar measure `μ`, and `x ∈ M = B.Levi E` with

`D_{G/M}(x) = relativeParabolicDiscriminant B E x = det(1 - Ad(x)⁻¹; 𝔤/𝔪) ≠ 0`.

Then the map `u ↦ x⁻¹ u⁻¹ x u` of `U`, the Library's `twistedRadicalFibre 1 B x` (its value is
computed by `coe_twistedRadicalFibre_one`), carries `μ` to

`|D_{G/M}(x)|_E^{-1/2} δ_P(x)^{1/2} μ`,

where `|·|_E` is the normalized absolute value `residueAbsoluteNNReal E` and `δ_P` is
`(LocalFieldData.ofInstances E).leviModulus B`.

## The factor

The Jacobian of `u ↦ x⁻¹ u⁻¹ x u` is `|det(1 - Ad(x)⁻¹; 𝔲)|_E`, so the image of `μ` is
`|det(1 - Ad(x)⁻¹; 𝔲)|_E⁻¹ μ`. The quotient `𝔤/𝔪` is `𝔲 ⊕ 𝔲̄`, and
`|det(1 - Ad(x)⁻¹; 𝔲̄)|_E = δ_P(x) |det(1 - Ad(x)⁻¹; 𝔲)|_E`, so
`|D_{G/M}(x)|_E = δ_P(x) |det(1 - Ad(x)⁻¹; 𝔲)|_E²`, which gives the factor of the statement.
For a general block shape the radical is not abelian. In block-entry coordinates, ordered by
the distance of the block entry from the diagonal, the map is triangular: the coordinates at
distance `k` of the image are `X_k - Ad(x)⁻¹ X_k` plus a polynomial in the coordinates at
distances less than `k`. This gives the same Jacobian.

## The proved case

`radicalConjugationPushforward_of_length_le_two` proves the statement when `B` has at most two
blocks. There `U` is abelian and the map is affine-linear in the coordinates
`twoBlockRadicalCoordinates`. The proof applies `map_twistedRadicalFibre` and
`inv_absolute_det_twistedUpperRadicalOperator` with `σ = 1` (and `isCyclicAlgebra_one`), and
`twistedRelativeParabolicDiscriminant_one`, which identifies the twisted relative discriminant
at `σ = 1` with `relativeParabolicDiscriminant`.
