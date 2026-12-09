# The centralizer algebras of a split chart as products over the upper places

Let `c` be an unramified chart at a prime `p` where every place of `E` above `p` splits in `K`
(`h : IsSplitAbovePrime E K p`), and `D` a test datum with unramified extension `L` of `ℚ_p` and
Frobenius `φ`. The modules `KottwitzSplitCentralizerChart` and
`KottwitzSplitTwistedCentralizerChart` describe the centralizer of `x ∈ G(ℚ_p)` as the units of
an algebra `C_x ⊂ Π_{w upper} M_n(K_w) × ℚ_p`, and the Frobenius twisted centralizer of
`δ ∈ G(L)` as the units of a `ℚ_p`-algebra `C'_δ ⊂ Π_{w upper} M_n(K_w ⊗ L) × L`. The module
`KottwitzSplitCentralizerHaarComparison` equips them with trace forms `B_x` and `B'_δ`.

This module splits both algebras, their trace forms and the unit Haar measures of the self-dual
measures of the trace forms into factors indexed by the upper places, plus one multiplier factor.

## Orthogonal sums and unit Haar measures (general)

- `nondegenerate_of_piBilinForm`, `nondegenerate_of_prodBilinForm`: the factors of a
  nondegenerate orthogonal sum of symmetric forms (`piBilinForm`, `prodBilinForm`, in
  `SelfDualPiStatement`) are nondegenerate. `piBilinForm_isSymm`, `prodBilinForm_isSymm`:
  orthogonal sums of symmetric forms are symmetric. `nondegenerate_of_isometry`: a symmetric form
  isometric to a nondegenerate symmetric form is nondegenerate.
- `isHaarMeasure_unitHaarOfAdditive`: for a finite-dimensional algebra over a nonarchimedean
  local field with its module topology, `unitHaarOfAdditive` of an additive Haar measure is a
  Haar measure on the units (`unitHaarDensity`).

## The ordinary side

- `upperCoordinate c h x w` is the matrix coordinate `π(x)_w ∈ M_n(K_w)` of `x`
  (`chartUnitsEquiv_val_fst`). `mem_chartCentralizerAlgebra_iff`: `(q, t) ∈ C_x` exactly when
  each `q_w` commutes with `π(x)_w`.
- `upperCommutant c h x w` is the commutant of `π(x)_w`, as a `ℚ_p`-algebra
  (`mem_upperCommutant_iff`).
- `chartCentralizerProdEquiv c h x : C_x ≃ₐ[ℚ_p] (Π_w Comm_w) × ℚ_p`, with `_apply_fst`,
  `_apply_snd`.
- `upperTraceForm w` is `(X, Y) ↦ Tr_{K_w/ℚ_p}(tr(X Y))` on `M_n(K_w)`, and
  `upperCommutantTraceForm c h x w` its restriction to `Comm_w`. `baseFieldMulForm p` is
  `(s, t) ↦ s t` on `ℚ_p`. Both are symmetric (`upperCommutantTraceForm_isSymm`,
  `baseFieldMulForm_isSymm`).
- `chartCentralizerTraceForm_eq_sum`: `B_x` is the orthogonal sum of the forms
  `upperCommutantTraceForm` and `baseFieldMulForm` under `chartCentralizerProdEquiv`.
- `chartCentralizerUnitsProdEquiv c h x : C_xˣ ≃* (Π_w Comm_wˣ) × ℚ_pˣ`.
  `isModuleTopology_upperCommutant`: `Comm_w` has the `ℚ_p`-module topology.
- `map_unitHaar_chartCentralizerUnitsProdEquiv`: assume `SelfDualPiStatement` and that `B_x` is
  nondegenerate. Then `chartCentralizerUnitsProdEquiv` carries
  `unitHaarOfAdditive C_x (pairingSelfDualMeasure ψ B_x)` to the product of the measures
  `unitHaarOfAdditive Comm_w (pairingSelfDualMeasure ψ B_w)` and
  `unitHaarOfAdditive ℚ_p (pairingSelfDualMeasure ψ (baseFieldMulForm p))`. The self-dual measure
  of `B_x` is carried to that of the orthogonal sum (`map_pairingSelfDualMeasure_of_isometry`).
  It is the product of the factor self-dual measures by the product formulas. The unit Haar
  measures follow (`map_unitHaarOfAdditive_ringEquiv` and the product formulas for
  `unitHaarOfAdditive`).

## The twisted side

- `upperFrobenius D w` is the entrywise Frobenius on `M_n(K_w ⊗ L)`.
  `upperExtensionCoordinate D h δ w` and `multiplierExtensionCoordinate D h δ` are the
  coordinates of `δ`.
- `upperTwistedCommutant D h δ w = {Y | δ_w Φ(Y) = Y δ_w}` and
  `multiplierTwistedAlgebra D h δ = {t | ν φ(t) = t ν}` (`twistedCentralizerSubalgebra`).
  `mem_twistedChartCentralizerAlgebra_iff`: membership in `C'_δ` is membership of each component.
- `twistedChartCentralizerProdEquiv D h δ : C'_δ ≃ₐ[ℚ_p] (Π_w C'_w) × L^φ`.
- `upperTwistedInclusion` and `multiplierTwistedInclusion` embed the factors linearly into `C'_δ`
  (`_val`). `upperTwistedTraceForm` and `multiplierTwistedTraceForm` are the restrictions of
  `B'_δ`. In `L`, they are `factorTrace (tr(Y Y'))` and `t t'`
  (`algebraMap_upperTwistedTraceForm`, `algebraMap_multiplierTwistedTraceForm`).
- `twistedChartCentralizerTraceForm_eq_sum`: `B'_δ` is the orthogonal sum of the factor forms,
  checked after the injective map `ℚ_p → L`.
- `twistedChartCentralizerUnitsProdEquiv`, `isModuleTopology_upperTwistedCommutant`,
  `isModuleTopology_multiplierTwistedAlgebra`, `finiteDimensional_upperTwistedCommutant`,
  `finiteDimensional_multiplierTwistedAlgebra`, `upperTwistedTraceForm_isSymm`,
  `multiplierTwistedTraceForm_isSymm`. The topologies are those of `KottwitzSplitTwistedCentralizerChart`.
- `map_unitHaar_twistedChartCentralizerUnitsProdEquiv`: assume `SelfDualPiStatement` and that
  `B'_δ` is nondegenerate. Then the unit Haar measure of the self-dual measure of `B'_δ` is
  carried to the product of the factor unit Haar measures, as on the ordinary side.

## Use

In the singular orbital identity at the split charts, the centralizer measures are normalized
by self-dual measures of the trace forms (`SelfDualCentralizerMeasures`, in
`KottwitzSplitChartSelfDualSingularIdentity`). The orbital integrals of the product test
functions factor over the upper places and the multiplier. These decompositions identify the
global normalized measures with products of factor measures. The convention of normalizing the
two centralizer measures compatibly is that of Arthur–Clozel, *Simple Algebras, Base Change,
and the Advanced Theory of the Trace Formula* (1989), Chapter 1.
