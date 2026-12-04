# The Hermitian step of Renard VII.1.3 on a covered maximal Levi

Module `Langlands.Covering.KazhdanPatterson.CoverTwoBlockHermitian`.

Let `σ` be a central two-cocycle on `GL_r(F)` with values in the `n`-th roots of unity, over a nonarchimedean local field with `(n : F) ≠ 0`. Let `D` be an open local splitting, which gives `σ.Extension` its topology. For a set `I` of simple roots, `M̃_I = kpStandardLevi σ I` is the covered standard Levi and `Ũ_J = kpStandardUnipotent σ D hn J` the lifted radical. The block determinant character `coveredLeviBlockRealPowerCharacter (kpRootShape r K) σ β` sends `x` to `∏ i, |det x_i| ^ β i`.

## Declarations

Real block determinant characters:

- `coveredLeviBlockRealPowerCharacter_eq_one_of_mem_kpLeviDeterminantUnit`: the character is trivial on the block determinant units `kpLeviDeterminantUnit σ K`, the elements whose block determinants have valuation zero.
- `coveredLeviBlockRealPowerCharacter_eq_one_of_isCompact`: the character is trivial on every compact subgroup of the covered Levi.
- `coveredLeviBlockRealPowerCharacter_eq_one_of_mem_kpStandardUnipotent`: the character of `M̃_K` is trivial on `Ũ_J ∩ M̃_K`, the elements of `M̃_K` that lie in the lifted radical `Ũ_J` of a standard parabolic subgroup.
- `isKPStandardCuspidal_twist`: if `χ` is a smooth character of `M̃_I`, trivial on `Ũ_J ∩ M̃_I` for every `J ⊂ I`, then the twist `ρ.twist χ` of a cuspidal representation `ρ` (`IsKPStandardCuspidal`) is cuspidal.

Scalar actions:

- `smul_of_injective` and `smul_of_surjective`: if an element acts by a scalar on the target of an injective morphism, it acts by the same scalar on the source. Likewise, an element that acts by a scalar on the source of a surjective morphism acts by it on the target.

Induction to the whole cover:

- `kpCoverInduction σ D hn I` is normalized parabolic induction `Aubert.General.normalizedInductionFunctor` from `M̃_I` to `σ.Extension` along the standard parabolic `M̃_I ⋉ Ũ_I`.
- `kpCoverInductionWholeLeviIso`: its pullback along `kpWholeLeviEquiv σ D` is isomorphic to the induction `kpLeviInduction σ D hn (Finset.subset_univ I)` to the covered Levi of all simple roots.

The Hermitian exchange:

- `kp_hermitian_exchange`, **the Hermitian exchange of Renard VII.1.3 on the cover**: let `r = s + 1` and `ϖ` a uniformizing element. Let `ρ` be an irreducible cuspidal representation of `M̃_I`, and `χ` a smooth character of `M̃_I` with these properties:
  - its values are real;
  - it is trivial on the center of the cover and on `Ũ_J ∩ M̃_I` for every `J ⊂ I`;
  - `ρ.twist χ` has a unitary central character.

  Let `X` be an irreducible smooth representation of the cover satisfying `KPStrictJacquetExponents σ D hn ϖ X`. If `X` embeds into `i(ρ) = (kpCoverInduction σ D hn I).obj ρ`, there is a nonzero morphism `i(ρ ⊗ χ ⊗ χ) → X`. If `i(ρ)` maps onto `X`, there is a nonzero morphism `X → i(ρ ⊗ χ ⊗ χ)`.

## Proofs

For the determinant units, the block determinants of such an element have valuation zero and hence normalized absolute value one (`LocalField.residueNormalizedAbsoluteValue_of_ord_eq`). For compact subgroups, the determinant order map `kpLeviDeterminantOrder σ K` has open kernel `kpLeviDeterminantUnit σ K` and takes values in a torsion-free group. The published `SmoothRealDescent.compact_subgroup_le_ker` then puts every compact subgroup into its kernel. For the radical, `Ũ_J ∩ M̃_K` is a union of compact subgroups (`kpStandardUnipotent_subgroupOf_isLimitOfCompactSubgroups`).

For `isKPStandardCuspidal_twist`, the published `Aubert.General.normalizedJacquetCharacterTwistEquiv` identifies the Jacquet module of the twist with a linear image of the Jacquet module of `ρ`, so it vanishes with it.

`kpCoverInductionWholeLeviIso` is the published `Aubert.General.GroupTransport.inductionIsoApp` along `kpWholeLeviEquiv σ D`.

For `kp_hermitian_exchange`, put `ρ₀ = ρ.twist χ`. The steps are as follows.
- `ρ₀` is irreducible, cuspidal by `isKPStandardCuspidal_twist`, and admissible by `isAdmissible_of_isKPStandardCuspidal`. It is unitarizable by `kpLeviCuspidal_unitarizable_of_unitaryCentralCharacter`, and `ρ₀.twist χ⁻¹ ≅ ρ`.
- Let `ω` be the central character of `ρ₀` restricted to the center of the cover. It is the central character of `i(ρ)`, by `Aubert.General.normalizedInductionCentralCharacter_acts` and the triviality of `χ` on the center of the cover, and it is unitary.
- Admissibility of `i(ρ)` (`Aubert.General.normalizedInductionFunctor_obj_isAdmissible`) passes to subrepresentations and to quotients (`Unramified.SphericalExistence.isAdmissible_of_surjective`). The central character passes by `smul_of_injective` and `smul_of_surjective`.
- Thus `X` is admissible with unitary central character `ω`. `kpSquareIntegrable_of_strictJacquetExponents` makes `X` square integrable modulo the center, and `kp_isUnitarizable_of_squareIntegrable` makes it unitarizable.
- The cover is unimodular (`kpCover_modularCharacter`). The quotient by the parabolic is compact (`kpParabolic_compactSpace`). The modular character of the parabolic is the restricted Haar modulus of `Ũ_I`, by `kpLevi_modularCharacter` and the unimodularity of the radical. These are the hypotheses of the published `Aubert.General.normalizedInduction_hermitianDuality`. It is applied to the unitarizable `ρ₀` and the characters `χ⁻¹` and `χ`, which satisfy `χ(m) * conj(χ⁻¹(m)) = 1` because `χ` is real. Its two conclusions are the two claims, transported along `i(ρ₀ ⊗ χ⁻¹) ≅ i(ρ)`.

## Sources

Renard, *Représentations des groupes réductifs p-adiques* (French version of 9 July 2026), proof of Theorem VII.1.3, printed pp. 225–226. There the constituent `π₁` is square integrable modulo the center by Casselman's criterion, hence unitary. As in the proof of Theorem VI.8.5, `ρ = ψ ρ₀` with `ρ₀` unitary and `ψ` a character of `M` with real values. The Hermitian dual of `i(ρ)` is `i(ψ⁻¹ ρ₀)`, by (IV.2.1.2) and IV.2.1, Remark 1, printed p. 97. The Library's `Aubert.General.normalizedInduction_hermitianDuality` proves the consequence of this identity and of the self-duality remark used here: for a nonzero admissible unitarizable `X`, an embedding `X ↪ i(ψ ρ₀)` gives a nonzero morphism `i(ψ⁻¹ ρ₀) → X`, and a surjection `i(ψ ρ₀) ↠ X` gives a nonzero morphism `X → i(ψ⁻¹ ρ₀)`. Kaplan, Lapid and Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Proposition 6.10, printed p. 1081, apply Renard's VII.1.3 to the covers of `GL_r`.

On the cover, the characters `ψ` are the real block determinant characters. Their triviality on compact subgroups and on the standard radicals is what keeps the twists cuspidal and lets them pass through the Jacquet functors.

The value on a determinant unit follows by evaluation of `coveredLeviBlockRealPowerCharacter_comp_determinantUnit`. [Real characters on the covered Levi](CoveredLeviRealUnitarization.md)
