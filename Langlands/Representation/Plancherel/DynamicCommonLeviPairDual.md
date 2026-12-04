# Duality for the round trip of two opposite parabolics with a common Levi

Let `χ` be a cocharacter of `G` with centralizer `M`, and let `ψ`, `ψ'` be two
cocharacters with the same centralizer, so that `P(ψ) = M U(ψ)` and
`P(ψ') = M U(ψ')` are decompositions over the literal Levi `M(F)`
(`commonDecomposition`). This module proves, for the actual compact integrals
`DynamicCommonLeviCompact.compactFamily` between these two parabolics, the
duality statements of Waldspurger, *La formule de Plancherel pour les groupes
p-adiques*, IV.1 (11) and IV.3 (2), in the form needed for opposite
parabolics whose Levi is that of another cocharacter.

- `pairHaarReciprocity`: if `U(ψ') = U(ψ)⁻` as subgroups of `G(F)`, the
  restrictions to `M(F)` of the modular characters of `U(ψ)` and `U(ψ')`
  multiply to `1`. This is the reciprocity
  `dynamicOppositeHaarReciprocity_of_reflection_centralSplitTorus` for `ψ`,
  read on the Levi of `χ`.
- `compactFamily_dualAdjunction`: if `U(ψ) ∩ U(ψ') = 1`, the two modular
  characters are reciprocal, and `K` is stable under the two Levi projections,
  then the integral from `P(ψ)` to `P(ψ')` on `A ⊗ z` and the integral back on
  the smooth contragredient `Ǎ ⊗ z⁻¹` are adjoint for the compact duality
  pairing `compactPictureDualPairing`. It specializes
  `OppositeIntertwiningDualAdjunction.compactPicture_dualAdjunction`, as
  `DynamicOppositeDualAdjunctionProof.forwardDualAdjunction` does for the
  opposite pair of a single cocharacter.
- `conjInv_mem_pairFullDomainRegion` and
  `inv_mem_pairFullDomainRegion_contragredient`: for admissible `A` with an
  invariant positive definite form, the conjugate inverse of a parameter of
  the full domain from `P(ψ)` to `P(ψ')` lies in the full domain back, and
  the inverse lies in the full domain back for `Ǎ`. They specialize
  `domain_eq_top_of_forward` and `domain_twist_eq_top_of_conjEquiv` (with
  `conjEquivSmoothContragredient`), as
  `DynamicOppositeConjugateDomain.mem_reverseFullDomainRegion_of_forward` and
  `inv_mem_reverseFullDomainRegion_contragredient` do for a single
  cocharacter. No compact-splitting hypothesis is used.
- `continuedCompositeRationalScalar_pair_contragredient`: under all these
  hypotheses, for continuations `p`, `q` of the two integrals on `A` and `p'`,
  `q'` on `Ǎ`, compact vectors `v` of `A` and `v'` of `Ǎ`, and `c ∈ ℂ`, the
  fraction extracted from `q' ∘ p'` by `v'` and `c ⟨v, ·⟩` equals the
  fraction extracted from `q ∘ p` by `v` and `c ⟨·, v'⟩`, composed with
  inversion of the parameter. The proof applies
  `continuedCompositeRationalScalar_dual` with the two adjunctions above on
  the given open sets of convergence, whose inverses lie in the convergence
  domains for `Ǎ` by the domain statements.
