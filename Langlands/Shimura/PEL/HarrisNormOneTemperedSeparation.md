# Fixed-measure tempered density from separation by tempered traces

Module `Langlands.Shimura.PEL.HarrisNormOneTemperedSeparation`, namespace
`Langlands.Shimura.KottwitzReal`.

This module reduces
`HarrisNormOneFixedMeasureTemperedOrbitalDensityStatement` (module
`Langlands.Shimura.PEL.HarrisTemperedOrbitalHaarScaling`) to the separation of regular
orbital integrals by tempered traces. The fixed-measure statement asks that, at every
regular point, one functional (the orbital integral on `TestFunction σ χ`) lies in the
pointwise closure of the span of the tempered trace functions. The traces and the
orbital integral are linear in the test. By the closure criterion
`Langlands.Analysis.mem_closure_span_iff_finsupp`, this membership is therefore
equivalent to the following. Every test whose tempered traces all vanish has vanishing
orbital integral. Separation of this kind is Harish-Chandra's theorem that tempered
characters determine regular orbital integrals. See Arthur, *Harmonic analysis of
invariant distributions* (1978), Theorem 2 and its corollary, p. 388, for Schwartz
functions; and Bouaziz, *Intégrales orbitales sur les groupes de Lie réductifs*,
Ann. Sci. ÉNS 27 (1994), Corollary 3.3.2 (c), p. 582, for compactly supported tests.
This module does not prove the separation. It proves the implication from separation to
the fixed-measure density statement.

## Declarations

- `TestFunction.combination σ a`: for finitely supported coefficients
  `a : TestFunction σ χ →₀ ℂ`, the test `∑_f a(f) • f`. The Library's `TestFunction`
  carries no module structure, so the module builds the combination explicitly.
  - Smoothness comes from `AlgebraInvolution.IsSmoothReal.add`, `IsSmoothReal.const_smul`
    and `isSmoothReal_const`.
  - Compact support on the norm-one group comes from `HasCompactSupport.add` and
    `HasCompactSupport.smul_left`.
  - Covariance under the positive scalars follows termwise from `TestFunction.equivariant`.
  - `TestFunction.combination_toFun` records the underlying function.
- `RealRepresentation.hasTrace_zero`, `RealRepresentation.HasTrace.add`,
  `RealRepresentation.HasTrace.const_smul`, `RealRepresentation.HasTrace.finsupp_sum`:
  `HasTrace` is linear in the test function. The trace-class operators add and scale
  (`isTraceClass_add`, `isTraceClass_smul`, `operatorTrace_add`, `operatorTrace_smul`),
  and so do the Bochner integrals defining them (`integral_add`, `integral_smul`). The
  finite-sum form is proved by induction on the support of the coefficients.
- `normOneTemperedTraceFunctions_combination`: each function in
  `normOneTemperedTraceFunctions D C χ μ` takes `TestFunction.combination σ a` to
  `∑_f a(f) θ(f)`. The trace value is unique (`RealRepresentation.hasTrace_unique`).
- `orbitalIntegral_combination`: at a semisimple point and for any `OrbitalMeasures`, the
  orbital integral of `TestFunction.combination σ a` is `∑_f a(f) O(f)`.
  The closed-orbit theorem gives integrability on the semisimple orbit for the test
  with its central scale. Covariance removes that scale by a nonzero constant.
  The Bochner integral then commutes with the finite linear combination.
- `NormOneOrbitalInTemperedTraceClosure.of_separation`: if every test whose tempered
  traces all vanish has vanishing orbital integral at the normalized point, then the
  orbital integral lies in the pointwise closure of the span of the tempered traces. Let
  `a` be a finite combination of evaluations that kills every tempered trace. By the two
  linearity results it kills them at the single test `TestFunction.combination σ a`,
  and separation makes the orbital integral of that test vanish. The closure criterion
  concludes.
- `HarrisNormOneTemperedOrbitalSeparation D C`: the separation statement. It covers every
  Haar measure `μ` on the norm-one group, every `γ` with `IsRegularSemisimple D C γ`,
  every `OrbitalMeasures D C μ γ 1`, every continuous `χ` on the real centre and every
  `f : TestFunction σ χ`. If `θ f = 0` for every `θ` in
  `normOneTemperedTraceFunctions.{u,v,w,0} D C χ μ`, then the orbital integral of `f` at
  `normalized σ γ` vanishes. The trace functions are those of tempered representations
  realized on Hilbert spaces in universe `0`, whose central characters agree with `χ⁻¹`
  on the positive scalars only. The tests are covariant under the positive scalars only.
- `fixedMeasureTemperedOrbitalDensity_of_separation`: `HarrisNormOneTemperedOrbitalSeparation D C`
  implies `HarrisNormOneFixedMeasureTemperedOrbitalDensityStatement.{u,v,w,h} D C` in every
  Hilbert-space universe `h`. The measures are chosen by `exists_isHaarMeasure_normOne`
  and `nonempty_normalized_orbitalMeasures`. The hypothesis at universe `h` implies the
  hypothesis at universe `0`, because the universe-`0` trace functions are among those
  at universe `h` (`normOneTemperedTraceFunctions_subset_ulift`, module
  `Langlands.Shimura.PEL.HarrisNormOneTemperedUniverse`).
