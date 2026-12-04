# Reduction of the twisted residue quotient to model, radical and descent inputs

This is an internal reduction, derived from published Library results and three published
statements. All objects have arbitrary universe `u`. The Prop-valued statement
`UnramifiedTwistedResidueQuotientInputsReductionStatement` says that
`UnramifiedTwistedResidueQuotientStatement` follows from
`UnramifiedParahoricModelStatement`, `UnramifiedUpstairsRadicalRootGenerationStatement`
(KP 8.4.12) and `UnramifiedTwistedReductiveQuotientDescentStatement`. The theorem
`unramifiedTwistedResidueQuotientInputsReduction` proves this implication.

## Notation

`F` is a nonarchimedean local field, `K = inertiaFixedField F`, `O = fixedFieldIntegers F`,
`Ω` the residue field of `O` and `𝓀[F]` that of `F`. `B` is a supplied building datum over `K`
for `G_K` with reduced building `B(G_K)`, and `A` is a semilinear apartment datum on `B`.
The point `y` satisfies `c σ • A.action σ y = y` for all `σ`, and `θ_σ(g) = c σ σ(g) (c σ)⁻¹`.
`E` is an `UnramifiedZeroDatum` with zero subgroup `G(K)^0`.

## Proof of the generic form `exists_twistedResidueQuotient_of_inputs`

1. Write `y = g · x` with `x` in the apartment. `UnramifiedParahoricModelStatement` with
   `Ωa = {x}` gives a relative-component model `D` over `O`. The translate of this singleton
   is `{y}`, whose pointwise fixer is the stabilizer of `y`. Hence the neutral integral
   points form `P = G(K)^0 ∩ G(K)_y`. `exists_isReductiveQuotient` (module `ReductiveQuotientExistence`)
   gives reductive quotient data `Q`. It applies because `Ω` is algebraically closed.
2. `P` is `θ_σ`-stable (`twisted_mem_zeroPoints_fixer`). Here `G(K)^0` is stable under
   coefficient conjugation (`UnramifiedZeroDatum.rationalConjugate_mem_zeroPoints`) and normal.
   The fixer of `y` is stable by `SemilinearApartmentData.twistedAction_smul`.
3. The descent statement gives `R` over `𝓀[F]` and `e : R_Ω ≅ Q.quotient`. Define
   `q = (map e⁻¹) ∘ Q.parahoricReduction` and `θP(g) = θ_φ(g)`. The θ clause holds by
   definition, and the Frobenius clause is the descent conclusion. Surjectivity follows from
   `parahoricReduction_surjective` over the Henselian ring `O` with perfect residue field,
   since a lift of `(map e.hom) z` maps to `z` under the composite by
   `rationalPoints_map_inv_hom` (module `Transport.Package`).
   The fixer bound is `P ≤ G(K)_y`.
4. Let `Y` be any chamber with a closure presentation through `y`. Its presentation gives
   `Y = g · facet(x₀)` and a point `x` of the facet closure with `g · [x] = y`. If `q p = 1`,
   injectivity of `rationalPoints.map e.inv` gives `Q.parahoricReduction p = 1`. By
   `ker_parahoricReduction`, `p` lies in `Q.positivePoints`. The theorem
   `radicalPreimage_fixes_facet` translates the model back to `x` by composing the generic
   isomorphism with the inner automorphism of `g⁻¹`. The radical preimage bound at `{x}`
   fixes `facet(x₀)` pointwise by KP 8.4.12 (`unramifiedRadicalPreimage_le_zeroFixer_facet`
   in `UnramifiedRadicalChamberFixation`). Translating back shows that `p` fixes every
   point of `Y` and hence preserves `Y`.
5. Transitivity is `UnramifiedZeroDatum.exists_zeroPoints_fixer_smul_chamber_eq` (module
   `SharpChamberClosureOrbit`) for `G(K)^0 ∩ G(K)_y = P`.

`unramifiedTwistedResidueQuotient_of_inputs` specializes the generic form to the building
datum `UnramifiedBuildingDescent.buildingData` and the semilinear datum
`UnramifiedBuildingDescent.semilinearData` of the target. It obtains `E` from
`Kottwitz.nonempty_unramifiedZeroDatum_baseChanged`.
