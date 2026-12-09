# Self-dual centralizer measures of a split chart in factor coordinates

At a split chart, `G(ℚ_p)` is `Π_{w upper} GL_n(K_w) × GL_1(ℚ_p)` (`baseCoordinates`) and
`G(L)` is `Π_{w upper} GL_n(K_w ⊗ L) × GL_1(L)` (`canonicalExtensionCoordinates`). The
centralizer of `x` and the Frobenius twisted centralizer of `δ` are products of the centralizers
of the coordinates. This module writes the self-dual centralizer measures of
`SelfDualCentralizerMeasures` (module `KottwitzSplitChartSelfDualSingularIdentity`), for
nondegenerate trace forms as in `NondegenerateSelfDualCentralizerMeasures` (module
`KottwitzSplitSelfDualConjugation`), in these coordinates. It also checks that the factor measures satisfy the normalization of the factor
singular identity (`FactorSelfDualMeasures`, module `KottwitzSplitChartFactorSingularStatement`),
and computes the lengths of the centralizer algebras. Throughout, `n = r + 1`.

## General results

- `eq_smul_map_prod_of_map_eq`: let `Ξ : C ≃ (Π_i H_i) × H₂` and `P : U ≃ (Π_i V_i) × V₂` be
  measurable equivalences and `Q : C → U` a map such that `P ∘ Q` acts on the coordinates of `Ξ` by
  measurable equivalences `φ_i : H_i ≃ V_i`, `φ₂ : H₂ ≃ V₂`. If `Q` carries `m` to `l • μU` and `P`
  carries `μU` to `(Π_i μ_i) × μ₂` (σ-finite factors), then
  `m = l • Ξ⁻¹_*((Π_i φ_i⁻¹_* μ_i) × φ₂⁻¹_* μ₂)`. The map `Q` is the measurable equivalence
  `P⁻¹ ∘ (Π_i φ_i × φ₂) ∘ Ξ`.
- `map_unitHaarOfAdditive_selfDual_of_algEquiv`: over a nonarchimedean local field `F`, an
  algebra isomorphism of finite-dimensional algebras with their module topologies, carrying a
  symmetric nondegenerate form `B` to `B'`, carries the unit Haar measure of the self-dual measure
  of `B` to that of `B'` (`map_unitHaarOfAdditive_ringEquiv`,
  `map_pairingSelfDualMeasure_of_isometry`).
- Lengths of rings over themselves: `length_compHom_eq` (restriction of scalars along a
  surjective ring homomorphism keeps the length), `length_self_pi_prod`
  (`len((Π_i A_i) × B) = Σ_i len(A_i) + len(B)`, from `Module.length_prod` and
  `Module.length_pi_of_fintype`), `length_self_ne_top` (a finite-dimensional algebra over a field
  has finite length, at most its dimension, by `Submodule.length_le_length_restrictScalars`) and
  `length_self_field` (a field has length `1`).

## The multiplier

- `baseMatrixOneEquiv_symm_apply'`, `continuous_baseMatrixOneEquiv`,
  `continuous_baseMatrixOneEquiv_symm`: the identification `ℚ_p ≅ M_1(ℚ_p)` and its continuity.
- `multiplierCentralizerUnitsEquiv y₁`: the centralizer of `y₁ ∈ GL_1(ℚ_p)` (all of
  `GL_1(ℚ_p)`) is `ℚ_p^×`, as topological groups.

## The ordinary side

Write `y = baseCoordinates c h x`, `Comm_w` for the upper commutant of `x` at `w`
(`upperCommutant`, with the trace form `upperCommutantTraceForm`), and `C_x` for the
centralizer algebra.

- `factorUpperCommutantEquiv c h x w`: the commutant `factorCommutant w (y_w)` of the coordinate
  `y_w` (with the canonical topology of `K_w`) is `Comm_w`. The map is the identity on matrices
  (`factorUpperCommutantEquiv_val`). It is an isometry for the trace forms
  (`upperCommutantTraceForm_factorUpperCommutantEquiv`).
- `factorCentralizerUnitsEquiv_val`, `continuous_factorCentralizerUnitsEquiv`,
  `continuous_factorCentralizerUnitsEquiv_symm`: `factorCentralizerUnitsEquiv` is the identity on
  matrices, and a homeomorphism.
- `upperCentralizerUnitsEquiv c h x w : glCentralizer y_w ≃ₜ* Comm_wˣ`
  (`upperCentralizerUnitsEquiv_val`).
- `mem_twistedCentralizer_id_iff_baseCoordinates`, `ordinaryCentralizerCoordinates c h x`: the
  centralizer of `x` is `Π_w glCentralizer y_w × glCentralizer y₁`, through `baseCoordinates`.
- `chartCentralizerUnitsProdEquiv_chartCentralizerEquiv`: the product decomposition
  `chartCentralizerUnitsProdEquiv` of `C_xˣ` and these coordinates are compatible.
- `chartCentralizerUnitsProdHomeomorph`: `chartCentralizerUnitsProdEquiv` as a homeomorphism.
- `upperCommutantTraceForm_nondegenerate`: if the trace form on `C_x` is nondegenerate, so are
  the factor forms (`chartCentralizerTraceForm_eq_sum`).
- `length_chartCentralizerAlgebra`: `len(C_x) = Σ_w len(factorCommutant w y_w) + 1`.
- `eq_smul_map_ordinaryCentralizerCoordinates_symm`: assume `SelfDualPiStatement` and that the
  trace form on `C_x` is nondegenerate. If
  `mx.map (chartCentralizerEquiv c h x) = l • unitHaarOfAdditive C_x (selfDual B_x)`, then `mx` is
  `l` times the transport by `ordinaryCentralizerCoordinates` of the product of the pullbacks of
  the factor unit Haar measures by `upperCentralizerUnitsEquiv` and
  `multiplierCentralizerUnitsEquiv`. This is `eq_smul_map_prod_of_map_eq` together with
  `map_unitHaar_chartCentralizerUnitsProdEquiv`.

## The twisted side

Write `z = canonicalExtensionCoordinates D h δ`, `C'_w` for the upper twisted commutant
(`upperTwistedCommutant`, form `upperTwistedTraceForm`), `L^φ` for the multiplier part
(`multiplierTwistedAlgebra`) and `C'_δ` for the twisted centralizer algebra.

- `factorTwistedCentralizerUnitsEquiv_val`, `continuous_factorTwistedCentralizerUnitsEquiv`,
  `continuous_factorTwistedCentralizerUnitsEquiv_symm`: `factorTwistedCentralizerUnitsEquiv` is
  the identity on matrices, and a homeomorphism.
- `factorUpperTwistedCommutantEquiv D h δ w`: `factorTwistedCommutant D w z_w` is `C'_w`, by the
  identity on matrices (`factorUpperTwistedCommutantEquiv_val`).
- `trace_tensor_eq_trace_factorTrace`:
  `Tr_{(K_w ⊗ L)/ℚ_p}(a) = Tr_{L/ℚ_p}((Tr_{K_w/ℚ_p} ⊗ id_L)(a))`. On `a ⊗ s` this is
  `LinearMap.trace_tensorProduct'`.
- `upperTwistedTraceForm_factorUpperTwistedCommutantEquiv`: the identification is an isometry from
  `factorTwistedCommutantTraceForm` (`[L : ℚ_p]⁻¹ Tr_{(K_w ⊗ L)/ℚ_p}(tr(X Y))`) to
  `upperTwistedTraceForm`. The value `q` of the latter satisfies
  `(Tr_{K_w/ℚ_p} ⊗ id_L)(tr(X Y)) = q` in `L`, and `Tr_{L/ℚ_p}(q) = [L : ℚ_p] q`.
- `mem_twistedCentralizer_twist_iff_canonicalExtensionCoordinates`,
  `twistedCentralizerCoordinates D h δ`: the twisted centralizer of `δ` is the product of the
  twisted centralizers of the coordinates `z_w` (for the entrywise Frobenius) and `z₁` (for
  `canonicalMultiplierTwist`), through `canonicalExtensionCoordinates`
  (`canonicalExtensionCoordinates_twist`).
- `upperTwistedCentralizerUnitsEquiv D h δ w`: the twisted centralizer of `z_w` as `C'_wˣ`.
- `mem_multiplierTwistedAlgebra_iff`, `multiplierTwistedFieldEquiv D h δ : ℚ_p ≃ₐ L^φ`
  (`multiplierTwistedFieldEquiv_val`): the multiplier part is the fixed field of Frobenius, which
  is `ℚ_p` (`isCyclicAlgebra_extensionFrobeniusEquiv`). The isomorphism is an isometry from
  `(s, t) ↦ s t` to the multiplier form
  (`multiplierTwistedTraceForm_multiplierTwistedFieldEquiv`).
- `multiplierTwistedCentralizerUnitsEquiv D h δ Ψ`: for an isomorphism `Ψ` from the centralizer
  of `y₁ ∈ GL_1(ℚ_p)` to the twisted centralizer of `z₁` by scalar extension, the twisted
  centralizer of `z₁` is `(L^φ)ˣ`. Its value is the entry of the `1 × 1` matrix
  (`multiplierTwistedCentralizerUnitsEquiv_val`).
- `twistedChartCentralizerUnitsProdHomeomorph`,
  `twistedChartCentralizerUnitsProdEquiv_twistedChartCentralizerEquiv`: the product decomposition
  of `C'_δˣ` as a homeomorphism, and its compatibility with the coordinates.
- `upperTwistedTraceForm_nondegenerate`: the factor forms of a nondegenerate trace form on `C'_δ`
  are nondegenerate.
- `eq_smul_map_twistedCentralizerCoordinates_symm`: assume `SelfDualPiStatement` and that the
  trace form on `C'_δ` is nondegenerate. If
  `md.map (twistedChartCentralizerEquiv D h δ) = l • unitHaarOfAdditive C'_δ (selfDual B'_δ)`, then
  `md` is `l` times the transport by `twistedCentralizerCoordinates` of the product of the
  pullbacks of the factor unit Haar measures.
- `factorSelfDualMeasures_upper`: the pullbacks of the unit Haar measures of the self-dual
  measures of the upper factor forms satisfy `FactorSelfDualMeasures` with the scalar `1`. The
  identifications with the factor commutants are isometries, and
  `map_unitHaarOfAdditive_selfDual_of_algEquiv` applies.
- `length_twistedChartCentralizerAlgebra`:
  `len(C'_δ) = Σ_w len(factorTwistedCommutant D w z_w) + 1`.
- `map_multiplierTwistedCentralizerUnitsEquiv_symm`: the pullback of the unit Haar measure of
  the self-dual measure on `L^φ` is the transport by `Ψ` of the pullback of the unit Haar measure
  of the self-dual measure of `(s, t) ↦ s t` on `ℚ_p`.

## Use

The module `KottwitzSplitChartSelfDualAssembly` uses these results to write the orbital integrals
at `x` and `δ` as products of factor orbital integrals. It then applies the factor singular
identity at the upper places and the fundamental lemma for `GL_1` at the multiplier. Normalizing
the measures on the centralizers of `x` and `δ` by one scalar through the inner twist is the
convention of Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula* (1989), Chapter 1.
