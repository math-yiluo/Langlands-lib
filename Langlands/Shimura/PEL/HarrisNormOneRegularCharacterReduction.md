# Harish-Chandra's regularity theorem gives regular Harris discrete-series characters

`HarrisNormOneRegularCharacterReductionStatement D C` states that Harish-Chandra's regularity
theorem for the characters of irreducible unitary representations,
`HarishChandraRegularCharacterStatement` (at the universes of the norm-one Harris Lie group,
its model space and the Hilbert spaces of the representations), implies
`HarrisNormOneDiscreteSeriesRegularCharacterStatement D C`: every Harris real discrete series `P`
whose centre acts through a character `χ⁻¹` has a regular character function, that is a function
`Θ` on the real group that is continuous on the regular semisimple locus, satisfies
`Θ(z g) = χ⁻¹(z) Θ(g)` for every central `z`, and represents the trace of `P` on every
centrally covariant test. The theorem `harrisNormOneRegularCharacterReduction` proves this
implication. This module does not prove Harish-Chandra's theorem itself.

## Proof

Let `G` be the real Harris group, `G₁` its norm-one subgroup with the Lie group structure of
its matrix realization, `K₁` the compact factor of the Harris stabilizer `K∞`, and `μ` a Haar
measure on `G₁`.

1. **The representation of `G₁`.** The restriction `π` of `P` to `G₁` is jointly continuous,
   unitary (a discrete series is unitary on the norm-one section), and topologically
   irreducible: `P` is recovered from `π` and the central character on the positive split
   centre (`extendNormOneAction_eq`), and irreducibility passes between them
   (`isTopologicallyIrreducible_extendNormOneAction_iff`).
2. **Continuity of the central character.** `RealRepresentation.continuous_of_hasCentralCharacter`
   shows that the central character of `P` is continuous: for a nonzero vector `x`,
   `ξ(z) = ⟪x, P(z)x⟫ / ⟪x, x⟫` and the action is jointly continuous.
3. **Admissibility.** `RealRepresentation.isAdmissible_normOneCompactStabilizer` shows that `π`
   is admissible on `K₁`. Every element `k` of `K∞` is the product of the positive scalar
   `scale k` and its norm-one representative in `K₁`. A continuous matrix representation `τ` of
   `K₁` therefore extends to the continuous representation
   `k ↦ ξ(scale k) · τ(normalized k)` of `K∞`, and every `K₁`-intertwiner from `τ` into `π` is a
   `K∞`-intertwiner from this extension into `P`. Hence the intertwiner spaces are finite
   dimensional by the admissibility of `P`. Admissibility then holds on a maximal compact
   subgroup `K ⊇ K₁` of `G₁` (`exists_normOneMaximalCompact`,
   `isAdmissible_iff_of_normOneCompactStabilizer_le`).
4. **Harish-Chandra's theorem on `G₁`.** The norm-one group is of the Harish-Chandra class
   (`isHarishChandraClass_normOne`), so the hypothesis gives `Θ₁` on `G₁` with
   `π.IsRegularCharacterFunction`.
5. **The character on `G`.** Put `Θ = extendFromNormOne σ χ⁻¹ Θ₁`, that is
   `Θ(g) = χ⁻¹(scale g) Θ₁(normalized g)`.
   - *Continuity.* `g ↦ χ⁻¹(scale g)` is continuous by step 2, `normalized` is continuous, and
     it maps regular semisimple points into Harish-Chandra's regular set of `G₁`
     (`isHarishChandraRegular_normalized`), where `Θ₁` is continuous.
   - *Central covariance.* `extendFromNormOne_central_mul` shows that the extension is
     covariant under the whole centre of `G` once the function on `G₁` is covariant under the
     central elements of norm one. A central `z` factors as `scale z` times a central element
     `z₀` of norm one, and the positive scalars are handled by `extendFromNormOne_scalar_mul`.
     The covariance of `Θ₁` under `z₀` is the covariance clause of
     Harish-Chandra's theorem, since `z₀` is central in `G₁` and acts on `π` by `χ⁻¹(z₀)`.
   - *Traces.* On `G₁` the extension is `Θ₁` (`extendFromNormOne_apply`). The restriction to
     `G₁` of a centrally covariant test is a compactly supported smooth function on the Lie
     group `G₁` (`isSmoothOnNormOne_iff_contMDiff`). The integrated operator `π(f)` is trace
     class with trace `∫ f Θ₁ dμ` by Harish-Chandra's theorem, and on each vector it is the
     Bochner integral `∫ f(g) P(g)x dμ(g)` (`integratedAction_apply`), whose integrand is
     continuous with compact support. This is the trace realization `RealRepresentation.HasTrace`.

## Sources

Harish-Chandra's regularity theorem is stated, with its sources, in the module
`Langlands.Representation.Archimedean.HarishChandraRegularCharacter`. The reduction from the real
Harris group to its norm-one subgroup through the central character is a direct argument and
follows no particular source.
