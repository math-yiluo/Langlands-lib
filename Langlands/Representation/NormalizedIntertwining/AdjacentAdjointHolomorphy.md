# Holomorphy of an adjacent exchange from holomorphy of its adjoint family

The Library states and proves, as `adjoint` (`AdjointStatement`, module
`Adjoint`), the following identity. Let the blocks π have invariant positive
definite Hermitian forms, and pair the induced representations by
integrating these forms over K = GL_N(O_F). Then the normalized operator
N(σ, π, s) has adjoint N(σ⁻¹, σπ, −σs̄), with the same blocks π.

This is the compact Hermitian form of the duality in Mœglin and Waldspurger,
*Le spectre résiduel de GL(n)*, §I.1 (4) (printed p. 607). MW state that
duality with the smooth contragredient blocks π̌ and the operator for σπ̌.
On p. 624, in the proof of part (i) of the lemma of §I.6.3, they apply it to the swapped
contragredient blocks, whose segment endpoints are reversed and negated.
For unitarizable blocks that are not self-dual the two versions involve
different representations. For example, a unitary character χ of GL_1(F)
with χ² ≠ 1 has contragredient χ⁻¹ ≠ χ.

This module derives a consequence of `adjoint` for the transposition
σ = (i j) of two adjacent blocks. Since σ⁻¹ = σ, the adjoint family is
N(σ, σπ, ·). If it is holomorphic at −σs̄, then N(σ, π, ·) is holomorphic
at s.

## Main statement

`adjacentSwap_normalizedHolomorphicAt_of_adjoint` assumes the following.

- Blocks π_k that are irreducible and admissible, each with an invariant
  positive definite Hermitian form h_k (`InvariantPositiveForm`).
- Indices i and j with j = i + 1, and a parameter s.
- `IsNormalizedHolomorphicAt` for the transposition (i j), the permuted
  blocks σπ and the point `permutedParameter (Equiv.swap i j) (fun k => -star (s k))`,
  that is, −σs̄.

It concludes `IsNormalizedHolomorphicAt` for (i j), π and s.

The theorem has no further hypotheses. It uses the Library's proved
theorems `adjoint`, `unnormalizedPresentationExistence_proof` and
`inversionPairFactorsExistence`.

## Auxiliary results

The first six results are compact-restriction and continuity lemmas. They
hold for arbitrary blocks, parameters and presentations (rational families),
and the measure results for any finite measure on K. They need no
irreducibility, admissibility or forms.

- `isLocallyConstant_compactRestriction_induced`: the restriction of an
  induced section to K = GL_N(O_F) is locally constant.
- `integrable_compactRestriction_pairing`: for a finite measure on K, any
  scalar function of the restrictions to K of two induced sections is
  integrable. Such a function is continuous on the compact group K.
- `compactRestriction_fixedNumerator_parameterPoint`: the fixed numerator of
  a presentation at the parameter point χ_t, restricted to K, equals the
  chart numerator at χ_t applied to the restriction.
- `compactRestriction_value_eq_smul`: the value of a presentation at t,
  restricted to K, is den(χ_t)⁻¹ times the chart numerator applied to the
  restriction.
- `continuous_fixedNumerator_linearMap`: a linear functional applied to the
  fixed numerator at χ_t is continuous in t. The fixed numerator depends
  polynomially on the parameter character, so the functional is a regular
  function of χ_t, which is entire in t.
- `continuous_integral_compactRestriction_fixedNumerator`: let Φ be linear in
  its second variable and let f₁ be a fixed induced section. Then the
  integral over K of Φ applied to the restrictions of f₁ and of the fixed
  numerator at χ_t is continuous in t. The integral is a linear functional
  of the second section, so the previous result applies.

The last result is the vanishing statement that the proof feeds to the
point cancellation of the adjacent slice.
`adjacentSliceNumerator_eq_zero_of_adjoint` assumes the following.

- σ = (i j) with j = i + 1.
- Blocks π_k that are irreducible and admissible, each with an invariant
  positive definite Hermitian form.
- A self-dual unnormalized presentation U of the operator for σ and π
  (`IsSelfDualUnnormalizedPresentation`).
- Inversion pair factors L, e for σ and π (`IsInversionPairFactors`), with
  L_{ij} ≠ 0.
- A slice presentation P′ on z ↦ (z at i, 0 elsewhere) that is an
  adjacent-slice normalization of U for L and e
  (`IsAdjacentSliceNormalization`).
- A normalized presentation Q of N(σ, σπ, ·) (`IsNormalizedPresentation`)
  that is regular at −σs̄.
- The denominator of P′ vanishes at s_i − s_j.

It concludes that the numerator of P′ at s_i − s_j vanishes on every
section.

## Proof

Write σ = (i j) and z₀ = s_i − s_j. The operator depends only on the
difference of the two exchanged parameters. The proof therefore works on
the slice with parameter z at i and 0 elsewhere, as in the module
`AdjacentStripHolomorphy`. The existence theorems give an unnormalized
self-dual presentation and inversion pair factors. From these,
`exists_normalizedPresentation_adjacentSwap` builds a normalized
presentation whose slice restriction is a normalized slice presentation.
`RationalFamily.exists_regularAdjacentSlice_of_vanishing` then reduces the
claim to a vanishing statement: for every normalized slice presentation
P′ whose denominator vanishes at z₀, the numerator of P′ at z₀ is zero.
Given that, it supplies a normalized slice presentation regular at z₀.
The pullback of that presentation to all parameters is a normalized
presentation of N(σ, π, ·) whose denominator at s equals the slice
denominator at z₀, so it is regular at s.

The vanishing statement is `adjacentSliceNumerator_eq_zero_of_adjoint`. Let
P′ be such a presentation and let f be a section at the slice point z₀.

1. Pulling P′ back to all parameters gives a normalized presentation R of
   N(σ, π, ·). Its denominator at t is the denominator of P′ at t_i − t_j,
   and its chart numerator at χ_t is that of P′ at χ_{t_i − t_j}.
2. Move along the line t(z) = s + (z − z₀)e_i, on which t(z)_i − t(z)_j = z
   and t(z₀) = s, and put x(z) = σ(−t(z)‾). By hypothesis there is a
   normalized presentation Q of N(σ, σπ, ·) that is regular at x(z₀) = −σs̄.
3. Let v be the section of I(π, 0) with the same restriction to K as f.
   Put u(z) = the fixed numerator of P′ at χ_z applied to v, a section of
   I(σπ, 0). For w in I(σπ, 0), put G(y) = the fixed numerator of Q at χ_y
   applied to w.
4. Choose a positive definite form H on ⊗_k π_{σ⁻¹ k} that is the product of
   the forms h_{σ⁻¹ k} on pure tensors. With the Haar measure
   `maximalCompactHaar` of K, this defines the definite inner product ⟨·, ·⟩ on I(σπ, 0) obtained by
   integrating H over K (`compactInducedCore`). Let β(y) be the integral over
   K of H applied to the reindexed values of G(y) and of v.
5. Take z with den_{P′}(z) ≠ 0 and den_Q(x(z)) ≠ 0. Then R is regular at
   t(z) and Q is regular at x(z) = −σ t(z)‾. The adjoint identity `adjoint`,
   applied to the sections of I(π, t(z)) and I(σπ, x(z)) with the
   restrictions of v and w, gives

   den_{P′}(z)⁻¹ ⟨w, u(z)⟩ = conj(den_Q(x(z)))⁻¹ β(x(z)),

   that is, conj(den_Q(x(z))) ⟨w, u(z)⟩ = den_{P′}(z) β(x(z)).
6. Both sides of the cleared identity are continuous in z, by the two
   continuity results above. The set {z : den_Q(x(z)) ≠ 0} is open and
   contains z₀, and the zeros of the nonzero regular function den_{P′} have
   dense complement (`dense_regularEval_ne_zero`). So z₀ lies in the closure
   of the set where the identity holds, and the identity holds at z₀.
7. At z₀ the denominator of P′ vanishes, and den_Q(x(z₀)) ≠ 0. Hence
   ⟨w, u(z₀)⟩ = 0 for every w, and definiteness gives u(z₀) = 0. The fixed
   numerator at the parameter point z₀ is the numerator of P′ at z₀
   composed with the parameter-change isomorphisms of the induced spaces,
   which are injective. So the numerator of P′ at z₀ vanishes on f.
