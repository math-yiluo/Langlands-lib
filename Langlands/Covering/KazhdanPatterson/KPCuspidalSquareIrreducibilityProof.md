# Irreducibility of the square of a genuine quasicuspidal representation

`kpCuspidalSquareIrreducibility` proves `KPCuspidalSquareIrreducibilityStatement`.
For the Kazhdan–Patterson covers `G r` of `GL_r(F)` attached to the Hilbert pairing
`H` (or its inverse) and a determinant twist exponent `c`, an irreducible quasicuspidal genuine representation `ρ` of
the cover of `GL_r(F)`, `r > 0`, and any genuine representation `τ` of the covered
Levi `GL_r × GL_r` that realizes the metaplectic tensor product of `(ρ, ρ)` with a
central character `ω`, the normalized induction of `τ` to the cover of `GL_{2r}(F)`
is irreducible.

This is the first step of the proof of Kaplan, Lapid and Zou, "Classification of
irreducible representations of metaplectic covers of the general linear group over a
non-archimedean local field" (Represent. Theory 27, 2023), Proposition 6.10(2),
p. 1081, where the irreducibility of `(ρ × ρ)_ω` for unitary `ρ` is deduced from their
Theorem 6.2. The Lean proof follows the route below, which replaces the appeal to
Theorem 6.2 by the covered cuspidal geometric lemma and a central-character argument.

## Proof

1. Unitary twist. `exists_isUnitarizable_kpRealPowerTwist_of_isKPQuasicuspidal` gives
   a real `s` such that `π = ρ ν^s` is unitarizable. The twist `π` is irreducible and
   quasicuspidal (`isKPQuasicuspidal_realPowerTwist_iff`), hence admissible
   (`isAdmissible_of_isKPQuasicuspidal_via_compactCoefficients`).
2. A good realization of the square of `π`.
   `exists_kpEqualBlockProduct_nonscalarJacquet` gives a realization `τ₀` of the
   metaplectic tensor product of `(π, π)` that is admissible and unitarizable, with a
   central element `z` of the covered Levi acting on `τ₀` by a scalar `c₀`, while `z`
   does not act by `c₀` on the normalized Jacquet module `J₀` of the normalized
   induction `I₀` of `τ₀`.
3. Length. `τ₀` is quasicuspidal on the Levi (`kpMetaplecticTensor_quasicuspidal`), so
   `kpEqualBlockCuspidalJacquet_length_and_subquotient`, applied with the Library's
   `kpLeviCuspidalGeometricLemma`, bounds the length of `J₀` by two.
4. Irreducibility of `I₀`. `I₀` is admissible (`isAdmissible_kpNormalizedInduction`)
   and unitarizable (the invariant form `kpNormalizedInductionPositiveForm`). The
   normalized induction of the trivial radical character is isomorphic to the
   normalized induction functor `I₁` of the semidirect decomposition of the parabolic,
   and the isomorphism carries `J₀` to the Jacquet module `J₁` of `I₁`. So `I₁` is
   admissible and unitarizable, `J₁` has length at most two, and `z` does not act on
   `J₁` by `c₀`. `isIrreducible_of_nonscalar_jacquet_and_repLength_le_two` shows that
   `I₁` is irreducible, hence so is `I₀`.
5. Transfer to the given realization. `IsGenuineMetaplecticTensorProduct.blockRealPowerTwist`
   shows that the common block twist of `τ` by `ν^s` realizes the tensor product of
   `(π, π)`. `kpProduct_irreducibility_independent`, with `kpMetaplecticTensorProduct`,
   says that irreducibility of the induction does not depend on the realization, so
   the induction of the twisted `τ` is irreducible. Finally
   `kpNormalizedInduction_isIrreducible_blockRealPowerTwist_const_iff` removes the
   common twist, which proves irreducibility of the normalized induction of `τ`.
