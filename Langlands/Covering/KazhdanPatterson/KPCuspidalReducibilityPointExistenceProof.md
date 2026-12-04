# Existence of a positive reducibility point on a genuine cuspidal line

`kpCuspidalReducibilityPointExistence` proves `KPCuspidalReducibilityPointExistenceStatement`.
For the Kazhdan–Patterson covers `G r` of `GL_r(F)` attached to the Hilbert pairing `H` (or its
inverse) and a determinant twist exponent `c`, and an irreducible quasicuspidal genuine
representation `ρ` of the cover of `GL_r(F)`, `r > 0`, there are a real `s > 0`, a map datum
`m` for the block cocycle of the equal-block Levi `GL_r × GL_r`, a central character `ω` and a
genuine representation `τ` of the covered Levi that realizes the metaplectic tensor product of
`(ρ, ρ ν^s)`, where `ν^s` is the real power twist `kpRealPowerTwist … s`, such that the
normalized induction of `τ` to the cover of `GL_{2r}(F)` is reducible.

This is the existence part of Kaplan, Lapid and Zou, "Classification of irreducible
representations of metaplectic covers of the general linear group over a non-archimedean local
field" (Represent. Theory 27, 2023), Proposition 6.10(2), p. 1081. There the reduction to a
unitary `ρ`, the irreducibility of `(ρ × ρ)_ω`, and the continuation argument of Zelevinsky
(*Induced representations of reductive p-adic groups II*, Ann. Sci. ÉNS 13 (1980), cited by them as §1.11) against the unboundedness of matrix coefficients for large
`s` are combined. The Lean proof follows that outline; the nonzero intertwiners needed by the
continuation argument come from the covered cuspidal geometric lemma instead of their
Theorem 6.2.

## Auxiliary statements

The file contains private lemmas used only by the main proof.

- `steinbergKPCocycle_eq_twist_zero`: the cocycle `steinbergKPCocycle … H c` equals the
  parameter-zero cocycle multiplied pointwise by `determinantTwist H c`. Both sides evaluate
  pointwise to the same product.
- `kpSignedBlockWeyl_not_mem_leviPreimage`: the lifted signed block swap
  `kpSignedBlockWeyl σ hn hr` does not lie in the covered equal-block Levi. Its image in
  `GL_{2r}(F)` is the block-diagonal matrix `diag(-1, 1)` times the block swap
  (`signedBlockWeyl_eq_sign_mul_blockWeyl`), and `diag(-1, 1)` lies in the Levi. So the block
  swap would lie in the Levi, but its entry at position `(0, r)` is `1`, while elements of the
  Levi vanish at entries whose row and column lie in different blocks
  (`mem_leviSubgroup_iff_blockIndex`).
- `conjugationIsoOfLinearEquiv` and `kpEqualBlockWeylConjugateIsoOfLinearEquiv`: a linear
  equivalence `A ≃ A'` that carries the action of `A` composed with conjugation by the signed
  swap to the action of `A'` gives an isomorphism from the Weyl transport
  `(kpEqualBlockWeylConjugate σ D hn hr).obj A` to `A'`.
- `memberShiftIso` and `memberShiftZeroIso`: twisting `ρ ν^t` by `ν^b` and then by `ν^a` is
  isomorphic to `ρ ν^d` when `a + (b + t) = d`, and to `ρ` when `a + (b + t) = 0`
  (`kpRealPowerTwistAddIso`, `kpRealPowerTwistZeroIso`).
- `exists_shifted_pair_of_balanced`: if a realization `A` of the metaplectic tensor product
  of `(ρ ν^{t - s/2}, ρ ν^{t + s/2})` has reducible normalized induction, then some
  realization of `(ρ, ρ ν^s)` has reducible normalized induction. The common block twist of
  `A` by `ν^{s/2 - t}` realizes the twisted pair
  (`IsGenuineMetaplecticTensorProduct.blockRealPowerTwist`). The two shift isomorphisms
  identify its blocks with `ρ` and `ρ ν^s` (`IsGenuineMetaplecticTensorProduct.of_block_isos`).
  A common twist of both blocks does not change irreducibility of the normalized induction
  (`kpNormalizedInduction_isIrreducible_blockRealPowerTwist_const_iff`).

## Proof

1. Unitary twist. `exists_isUnitarizable_kpRealPowerTwist_of_isKPQuasicuspidal` gives a real
   `t` such that `π = ρ ν^t` is unitarizable. The twist `π` is irreducible
   (`kpRealPowerTwist_isIrreducible_iff`) and quasicuspidal
   (`isKPQuasicuspidal_realPowerTwist_iff`), hence admissible
   (`isAdmissible_of_isKPQuasicuspidal_via_compactCoefficients`).
2. Levi map datum. The pairing `H` is skew: `H x y · H y x = 1`
   (`KTheory.hilbertNormResidue_mul_swap`, also for the inverse pairing). So
   `blsBlockMapData_of_finiteCoefficients` gives the map datum `m` from the block cocycle of
   the equal-block Levi to the cover of `GL_{2r}(F)`.
3. A realization of the square. `exists_kpEqualBlockProduct_nonscalarJacquet` gives a central
   character `ω₀` and a realization `τ₀` of the metaplectic tensor product of `(π, π)` that is
   irreducible (as every realization is), admissible and unitarizable.
4. Weyl invariance. `kpMetaplecticTensorProduct` says that two realizations of the
   metaplectic tensor product of `(π, π)` with the same central character are isomorphic,
   for the cocycle `steinbergKPCocycle … H c`. This uniqueness transfers to the cover of the
   statement through `steinbergKPCocycle_eq_twist_zero`. Let `w = kpSignedBlockWeyl σ hn hr`.
   Since `w` normalizes the covered Levi and `w⁻¹` does not lie in it,
   `kpTwoBlockWeylConjugate`, applied with `g = w⁻¹`, gives a realization `τ'` of the same
   tensor product with the same central character `ω₀`, together with a linear equivalence
   `τ₀ ≃ τ'` that carries the action conjugated by `w` to the action on `τ'`. Uniqueness gives
   `τ' ≅ τ₀`, and `kpEqualBlockWeylConjugateIsoOfLinearEquiv` turns these into an isomorphism
   between the Weyl transport of `τ₀` and `τ₀`.
5. The square. `kpCuspidalSquareIrreducibility` shows that the normalized induction of `τ₀`
   is irreducible.
6. The balanced family. For real `s` let `A s` be the twist of `τ₀` by
   `coveredLeviBlockRealPowerTwist` with the balanced exponents `kpBalancedExponents hr s`
   `= (-s/2, s/2)`. By `IsGenuineMetaplecticTensorProduct.blockRealPowerTwist`, `A s`
   realizes the metaplectic tensor product of `(π ν^{-s/2}, π ν^{s/2})`, so it is
   quasicuspidal on the Levi (`kpMetaplecticTensor_quasicuspidal`).
7. Opposite maps. For `s > 0`, `exists_kpBalancedInductionMap_of_cuspidal`, applied to `τ₀`
   with steps 4 and 6, gives an intertwiner from the normalized induction of `A s` to that of
   `A (-s)` that is nonzero on some vector.
8. Continuation. `exists_pos_reducible_kpBalanced_of_opposite_map`, applied with steps 3, 5
   and 7, gives `s > 0` such that the normalized induction of `A s` is reducible.
9. Shift. Since `π ν^{∓s/2}` is `ρ ν^{t ∓ s/2}`, `exists_shifted_pair_of_balanced` turns
   `A s` into a realization `τ` of `(ρ, ρ ν^s)` with reducible normalized induction. Together
   with `s` and `m`, this is the conclusion of the statement.
