# Normalized operators are isometries at imaginary parameters

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryIsometry`.

Fix an archimedean parameter system `S` for `F` (`ℝ` or `ℂ`), `a ∈ Fˣ`, a block shape `B`,
irreducible admissible blocks `π` and a permutation `σ` of the blocks. Assume the adjoint
relation `AdjointFor F S` (Mœglin–Waldspurger §I.1 (4)) and the cocycle relation
`NormalizedCocycleFor F S` (§I.1 (1)). Let `s` have all exponents imaginary
(`Re s_l = 0` for every `l`), so that `-s̄ = s`. Let `P` be a normalized presentation of
`N(σ, π, ·)` regular at `s`, and `Q` one of `N(σ⁻¹, σπ, ·)` regular at `σs`.

## Main results

- `neg_star_eq_self`: if `Re s_l = 0` for all `l`, then `(l ↦ -conj s_l) = s`.
- `value_comp_value_eq`: as functions on `GL_N(F)`,
  `Q.value (σs) (P.value s f) = f` for every `f ∈ I(π, s)_K`. By the cocycle relation with
  `σ' = σ⁻¹`, compared with the identity presentation `identityPresentation π` for
  `σ⁻¹σ = 1` (normalized by `identityPresentation_isNormalized`), the composite of the
  numerators is `P.den s · Q.den (σs)` times the identity.
- `pairing_value_eq`: let `h_i` be invariant positive forms on the blocks, skew under the real
  Lie algebras, and `H₀`, `H` sesquilinear forms on functions on the block Levis of `B` and
  `σB` with `H₀(⊗ v_i, ⊗ w_i) = ∏_i h_i(v_i, w_i)` and
  `H(⊗ v_i, ⊗ w_i) = ∏_i h_{σ⁻¹ i}(v_i, w_i)`. Then for every Haar measure `μ` on `K` and every
  `f ∈ I(π, s)_K`,
  `∫_K H((Af)(k), (Af)(k)) dμ = ∫_K H₀(f(k), f(k)) dμ` with `A = P.value s`, where values at
  `k` are slices.

## Proof of `pairing_value_eq`

Apply `AdjointFor` at `s` to `A = P.value s` and `A' = Q.value (σ(-s̄))`, with
`g ∈ I(σπ, σ(-s̄))_K` the vector with the same underlying function as `Af` (this uses
`σ(-s̄) = σs`). The slices lie in the tensor products of the `(𝔤, K)`-modules
(`slice_mem_kFiniteLeviProduct`). The adjoint identity gives
`∫_K H(g(k), (Af)(k)) = ∫_K H₀((A'g)(k), f(k))`. Since `σ(-s̄) = σs`, the vector `A'g` has the
underlying function of `Q.value (σs) (Af)`, which is `f` by `value_comp_value_eq`; and `g(k)`
is the slice of `Af` at `k`.

## Origin

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1 (1) and (4), printed p. 607: the cocycle relation and the adjoint relation of
  the normalized operators.
- J. Arthur, *Intertwining operators and residues I. Weighted characters*, J. Funct. Anal.
  84 (1989), 19–84, Theorem 2.1 (R2) and (R4), printed pp. 28–29: the product rule and the
  adjoint rule `R_{P'|P}(π_λ)* = R_{P|P'}(π_{-λ̄})` for unitary `π`. For imaginary `λ`,
  `-λ̄ = λ`, and the two rules together show that the normalized operators are unitary; the
  theorem `pairing_value_eq` is this argument for MW's normalization.
