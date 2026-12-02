# Inertia acts trivially on the cohomology of a variety with a smooth proper model: proof

The module `Langlands.Cohomology.EtaleSmoothProperInertia.Proof` proves the
proposition `SmoothProperModelInertiaStatement` of
[Statement](Statement.md). The theorem is

```lean
theorem smoothProperModelInertia : SmoothProperModelInertiaStatement.{wS, wR}
```

The source of the result is Milne, *Étale cohomology* (1980), VI, Corollary 4.2
(printed p. 230), smooth specialization of cohomology groups. The implemented
proof does not pass through the local constancy of `R^q f_* 𝓜` on
`Spec O_(v)`. It uses a strictly henselian ring fixed by inertia and the
specialization isomorphism over that ring, as follows.

## Route

Fix the data of the statement and `i ∈ localInertia v`, with
`σ = localRestriction v (chosenClosureEmbedding (FinitePlace.embedding v)) i`.

1. Inertia-fixed ring (`exists_strictlyHenselian_inertiaFixed`,
   [InertiaFixedRing](InertiaFixedRing.md)). There are a strictly henselian local
   ring `A` and ring maps `φ : O_(v) ⟶ A`, `ι : A ⟶ F̄`. Their composite is the
   inclusion `O_(v) ⟶ F ⟶ F̄`, and `σ ∘ ι = ι`. Concretely `A` is the ring of
   inertia invariants `(B_Q)^{I_Q}` at the prime `Q` of the integral closure of
   `O_(v)` in `F̄` cut out by the chosen embedding of `F̄` into an algebraic
   closure of the completion `F_v`.
2. The base change square. Pasting the two given pullback squares
   (`IsPullback.paste_horiz`) exhibits `X̄` as `𝒳 ×_{O_(v)} F̄`, with projections
   `π ≫ j` and `s̄`. The structure map `Spec F̄ ⟶ Spec O_(v)` equals
   `Spec (ι ∘ φ)`.
3. Arithmetic. `N ≠ 0`, because `0 ∈ v.asIdeal`. `N` is a unit in `O_(v)`: this
   ring is the localization of the integers of `F` at `v`, and `N ∉ v.asIdeal`.
4. The geometric core (`cohomologyPullbackWithCoefficients_eq_id_of_strictlyHenselian`,
   [StrictlyLocalModel](StrictlyLocalModel.md)), applied to `f`, the square of
   step 2, `g σ` with `g σ ≫ π ≫ j = π ≫ j` and the ring map underlying `σ`.
   The operator of `g σ` on `H^q(X̄, (π ≫ j)⁻¹ 𝓜)`, with the canonical
   coefficient map, is the identity.
5. Change of coefficients. The statement concerns `H^q(X̄, π⁻¹ M)` with the
   coefficient map `inverseImageComp R π (g σ)` followed by `inverseImageCongr`,
   which is `projectionInverseImageIso R π π (g σ)` at `M`. The proof applies
   `cohomologyPullbackWithCoefficients_eq_id_iff_of_comm` of
   [FixedEndomorphism](FixedEndomorphism.md) twice.
   - From `(π ≫ j)⁻¹ 𝓜` to `π⁻¹ j⁻¹ 𝓜`, along the triangle comparison
     `projectionInverseImageIso R j (π ≫ j) π`. The required square is the
     pasting lemma `projectionInverseImageIso_paste` of
     `Langlands.Geometry.EtaleCoefficientDiagramPullback`.
   - From `π⁻¹ j⁻¹ 𝓜` to `π⁻¹ M`, along `π⁻¹` of the given isomorphism
     `j⁻¹ 𝓜 ≅ M`. The required square is naturality of
     `projectionInverseImageIso R π π (g σ)`.

## Supporting modules

The geometric core rests on smooth proper specialization for the Library's
étale cohomology over a strictly henselian base
([StrictlyLocalPullback](StrictlyLocalPullback.md)). That module transfers the
specialization theorem of the weil-conjectures package
(`Etale.isIso_upperStar_map_lowerStar_map_unit_of_smooth_of_isProper`) through
the following modules:

- [PullbackExt](PullbackExt.md): Library cohomology pullback from `Ext` groups;
- [LiftExt](LiftExt.md) with `Langlands.Geometry.EtaleCoefficientUniverseLift`,
  `Langlands.Geometry.EtaleCoefficientUniverseLiftInjective` and
  `Langlands.Geometry.EtaleCoefficientUniverseLiftInverseImage`: the passage from
  sheaves of `R`-modules in the universe `u` to sheaves of `ULift R`-modules in
  the universe `u + 1`;
- [RingChangeExt](RingChangeExt.md) and
  [TorsionSpecializationExt](TorsionSpecializationExt.md): the passage to
  coefficients killed by `N`;
- [SpecializationExt](SpecializationExt.md): the specialization theorem on
  `Ext` groups;
- `Langlands.CategoryTheory.DerivedPlusGeneratorDetection` and
  `Langlands.CategoryTheory.ExtMapTransfer`: general facts on derived categories
  and `Ext` groups.

[LiftLocallyConstant](LiftLocallyConstant.md) translates the Library's
`IsFiniteLocallyConstantEtaleSheaf` into the finiteness hypothesis of
weil-conjectures.
