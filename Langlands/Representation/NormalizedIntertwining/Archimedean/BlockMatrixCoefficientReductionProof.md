# Matrix coefficients of the blocks from unitary globalization and analyticity

This module proves

```
theorem blockMatrixCoefficientReduction : BlockMatrixCoefficientReductionStatement
```

the implication, stated in the module
`Langlands.Representation.NormalizedIntertwining.Archimedean.BlockMatrixCoefficientReduction`,

```
UnitaryGlobalizationStatement.{0, 0, 0} → AnalyticMatrixCoefficientStatement.{0, 0, 0, 0}
  → BlockMatrixCoefficientStatement.
```

It proves neither hypothesis. The same implication is
`blockMatrixCoefficientStatement_of_globalization`, assembled from
`blockMatrixCoefficientFor_real_of_globalization` (`BlockMatrixCoefficientFor ℝ`) and
`blockMatrixCoefficientFor_complex_of_globalization` (`BlockMatrixCoefficientFor ℂ`).

## Proof

Fix `F = ℝ` or `ℂ`, a block `b : Block F n` that is irreducible and admissible, a `K`-invariant
positive form `h` skew under `𝔤𝔩_n(F)`, and a Haar measure `μK` on `K = unitaryCompact F n`. The
group `GL_n(F)` carries the Library's real reductive group structure `glReal n` or
`glComplex n`, written `R`, with maximal compact subgroup the unitary matrices
(`glReal_mem_maximalCompact_iff`, `glComplex_mem_maximalCompact_iff`), identity map to units,
and Lie algebra all of `𝔤𝔩_n(F)` (from `Langlands.RealReductive.generalLinearStructure`).

1. *Part (i).* `Block.exists_orbitFunctional_inner` (module
   `Langlands.Representation.NormalizedIntertwining.Archimedean.BlockOrbitKernel`) gives, for
   each `u`, a finitely supported `θ_u` with `h(u, v) = Λ_{θ_u}(v)` for all `K`-finite `v`. It
   uses only admissibility.
2. *The block as a `(𝔤_ℂ, K)`-module for `R`.* Through `toUnitaryMatrix` and
   `complexInclusion` (module
   `Langlands.Representation.NormalizedIntertwining.Archimedean.BlockHarishChandra`), the
   block is a `(𝔤_ℂ, K)`-module `(ρ, π)` for `R` (`Block.isGKModule_comp`). It is admissible,
   since admissibility passes along `toUnitaryMatrix`, which has the section
   `unitaryMatrixToMaximalCompact`, a continuous group homomorphism
   (`Block.isAdmissibleGKModule_comp`). It is finitely
   generated (`Block.isFinitelyGeneratedGKModule_comp`): a nonzero vector generates a nonzero
   submodule for `R`. Since `toUnitaryMatrix` is surjective (it has the section above) and
   `R.lieAlgebra = ⊤`, this submodule is stable under `Matrix.unitaryGroup (Fin n) F` (that is,
   `O(n)` for `F = ℝ` and `U(n)` for `F = ℂ`) and under `ℂ ⊗[ℝ] 𝔤𝔩_n(F)`. By irreducibility
   of the block it is everything. The form `h`, composed with `toUnitaryMatrix`
   (`InvariantPositiveForm.comp`), is `K`-invariant and skew under `R.lieAlgebra`.
3. *Unitary globalization.* The existence half of `UnitaryGlobalizationStatement` gives a
   unitary Hilbert representation `H` of `GL_n(F)` and a linear isomorphism `e` from the block
   onto `harishChandraSpace R H` intertwining `ρ` and `π` with the action of `K` and the
   derivatives of `𝔤`, with `⟨e v, e w⟩ = h(v, w)`. The transported module
   (`transportRep e ρ`, `transportLie e π`, module
   `Langlands.Representation.Archimedean.GKModuleTransport`) is the Harish-Chandra module of
   `H` (`isHarishChandraModuleOf_transport`).
4. *`Z(𝔤_ℂ)`-finiteness.* For `glReal n` and `glComplex n`, every `Ad(g)` fixes the centre of the
   enveloping algebra (`glReal_envelopingAdjoint_center`, `glComplex_envelopingAdjoint_center`,
   from `Langlands.RealReductive.innerType`: by its third part, the property
   `RealReductiveGroup.IsConnectedRealPoints`, which is `glRealConnectedRealPoints` and
   `glComplexConnectedRealPoints`, gives inner type, and by its second part inner type gives
   the invariance of the centre). This argument needs only the property
   `IsConnectedRealPoints`, for every `n`; it does not use connectedness of `GL_n(F)`, which
   fails for `GL_n(ℝ)` with `n ≥ 1`. So every vector of the
   admissible module `(ρ, π)` is `Z(𝔤_ℂ)`-finite (`isEnvelopingCenterFinite_of_admissible`,
   module `Langlands.Representation.RealReductive.AdmissibleCenterFinite`), and this passes to
   the transported module (`isEnvelopingCenterFinite_transport`).
5. *Determination of coefficients* (`Block.exists_unitary_coefficient`). Apply part (b) of
   `AnalyticMatrixCoefficientStatement` with `π = H`, the subspace `X` the whole Harish-Chandra
   space of `H`, the second representation `π' = rightRegularFrechet` on `C(GL_n(F), ℂ)`
   (module `Langlands.Representation.RealReductive.RightRegularFrechet`), the map
   `T = Block.toRegular ∘ e⁻¹` (module
   `Langlands.Representation.NormalizedIntertwining.Archimedean.BlockSmoothVectors`), and the
   functionals `ℓ = ⟨e u, ·⟩` and `ℓ' = Λ_{θ_u}` (`orbitFunctionalCLM`). The intertwining
   conditions on `T` are `Block.toRegular_gkRep` and `Block.toRegular_gkLie`, for every vector
   of `X`. Part (b) needs the coefficients to agree on `K` at every vector of the stable
   subspace `X`, not only at `e v`, and they do. For every `k ∈ K` and every `K`-finite
   function `w` of the block,
   `⟨e u, H(k) e w⟩ = ⟨e u, e ρ(k) w⟩ = h(u, ρ(k) w) = Λ_{θ_u}(R(k) w)`. The last equality is
   the defining property of `θ_u` applied to `ρ(k) w = R(k) w`. Hence
   `⟨e u, H(x) e v⟩ = Λ_{θ_u}(R(x) v)` for every `x ∈ GL_n(F)`, and for every `θ_u`
   representing `h(u, ·)`.
6. *Parts (ii) and (iii)* (`Block.matrixCoefficient_of_globalization`). By step 5,
   `Λ_{θ_u}(R(x) v) = ⟨e u, H(x) e v⟩` and `Λ_{θ_v}(R(x⁻¹) u) = ⟨e v, H(x⁻¹) e u⟩`. Unitarity
   gives `⟨e u, H(x) e v⟩ = ⟨H(x⁻¹) e u, e v⟩ = conj ⟨e v, H(x⁻¹) e u⟩`, which is (ii). The
   Cauchy–Schwarz inequality and unitarity give
   `|⟨e u, H(x) e v⟩| ≤ ‖e u‖ ‖e v‖ = √(Re h(u, u)) √(Re h(v, v))`, which is (iii).

Both hypotheses are used at universe `0`: the group `GeneralLinear n F`, its matrix algebra and
all carrier spaces (`b.KFinite`, the Hilbert space of `H`, `C(GL_n(F), ℂ)`) live in `Type`.

## Sources

The route is the one described in the Markdown page of `BlockMatrixCoefficientStatement`,
following N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988: Theorem 6.A.4.2,
printed pp. 221–224 (unitary globalization), and 3.4.9 and Theorem 3.4.11 with its proof,
printed pp. 85–86 (analyticity and determination of coefficients through `G = K G⁰`). Wallach's
3.4.9 assumes that the Casimir operator acts finitely on `H_K`. The Library's
`AnalyticMatrixCoefficientStatement` assumes finiteness under the whole centre `Z(𝔤_ℂ)` for the
vectors considered, and step 4 supplies exactly that. Part (i)
is proved with a single reproducing weight on `K` in place of `K`-isotypic projections; see the
Markdown page of `BlockOrbitKernel`.
