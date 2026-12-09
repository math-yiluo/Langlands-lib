# Self-dual centralizer measures under twisted conjugation

The singular orbital identity at the split charts for self-dual centralizer measures
(`SelfDualSingularOrbitalIdentityAt`, module `KottwitzSplitChartSelfDualSingularIdentity`)
concerns a twisted representative `δ ∈ G(L)` whose ordered norm is only associated with `γ`.
This module states the variant of that identity in which the trace forms of both centralizer
algebras are also assumed nondegenerate, derives the tangent-volume identity
`SingularOrbitalIdentityAt` from it, and reduces it to representatives whose norm is exactly the
scalar extension of `x`. Twisted conjugation by a suitable `g ∈ G(L)` carries `δ` to such a
representative and preserves everything in the identity.

## Twisted conjugation of twisted centralizer subalgebras (general)

Let `R` be a commutative ring, `C` an `R`-algebra, `Φ` an `R`-algebra automorphism of `C`,
`u ∈ C` and `g ∈ Cˣ`.

- `map_mul_map_inv_units`: `Φ(g) Φ(g⁻¹) = 1`.
- `twistedCentralizerSubalgebraConj Φ u g`: `v ↦ g⁻¹ v g` is an `R`-algebra isomorphism from
  the twisted centralizer subalgebra `{v | u Φ(v) = v u}` (`twistedCentralizerSubalgebra`) onto
  that of `g⁻¹ u Φ(g)`. If `u Φ(v) = v u`, then
  `(g⁻¹ u Φ(g)) Φ(g⁻¹ v g) = g⁻¹ u Φ(v) Φ(g) = g⁻¹ v u Φ(g) = (g⁻¹ v g)(g⁻¹ u Φ(g))`, and
  conversely.
- `length_self_eq_of_ringEquiv`: isomorphic rings have the same length as modules over
  themselves. A ring isomorphism `e` is an `e`-semilinear bijection, and
  `Submodule.orderIsoMapComapOfBijective` identifies the lattices of left ideals.

## Twisted conjugation at a split chart

Let `h : IsSplitAbovePrime E K p`, `D` a test datum with unramified extension `L` of `ℚ_p`,
Frobenius twist `τ` (`D.twist`) and chart Frobenius `Φ` (`chartFrobenius`). For
`g, δ ∈ G(L)` write `ĝ`, `δ̂` for their chart values (`extensionChartUnitsEquiv`). Write `C'_δ`
for the twisted centralizer algebra (`twistedChartCentralizerAlgebra`) and `B'_δ` for its trace
form (`twistedChartCentralizerTraceForm`).

- `extensionChartUnitsEquiv_twistedConj`: the chart value of the twisted conjugate
  `g⁻¹ δ τ(g)` is `ĝ⁻¹ δ̂ Φ(ĝ)`.
- `twistedChartCentralizerConj D h g δ : C'_δ ≃ₐ[ℚ_p] C'_{g⁻¹ δ τ(g)}`, `v ↦ ĝ⁻¹ v ĝ`
  (`twistedChartCentralizerConj_val`).
- `twistedChartCentralizerTraceForm_conj`: it is an isometry for the trace forms. The trace
  pairing in `L` is invariant under simultaneous conjugation of the matrix parts
  (`chartTracePairing_conj`), and the multiplier part is unchanged because `L` is commutative.
- `twistedChartCentralizerEquiv_twistedCentralizerConj`: the unit group descriptions
  `twistedChartCentralizerEquiv` intertwine `twistedCentralizerConj` (conjugation by `g⁻¹` on
  twisted centralizers) with the unit map of `twistedChartCentralizerConj`.
- `NondegenerateSelfDualCentralizerMeasures h ψ mx md`: the trace forms `B_x` on
  `C_x = chartCentralizerAlgebra c h x` (`chartCentralizerTraceForm`) and `B'_δ` are
  nondegenerate, and `SelfDualCentralizerMeasures h ψ mx md` holds: `mx` and `md` are one
  multiple `l` of the unit Haar measures of the self-dual measures of `B_x` and `B'_δ` for the
  character `ψ` of `ℚ_p`. Self-dual measures are defined through Fourier inversion, which needs
  nondegenerate forms; the transport below and the product decompositions of the module
  `KottwitzSplitSelfDualFactorMeasures` use both nondegeneracy conditions.
- `nondegenerateSelfDualCentralizerMeasures_twistedConj`: if `mx` and `md` satisfy
  `NondegenerateSelfDualCentralizerMeasures h ψ mx md`, then so do `mx` and the transport of
  `md` along `twistedCentralizerConj`. The trace form on `C'_{g⁻¹ δ τ(g)}` is nondegenerate because it is
  isometric to `B'_δ` (`nondegenerate_of_isometry`). The unit Haar measure of the self-dual
  measure of `B'_δ` goes to that of `B'_{g⁻¹ δ τ(g)}`, by `map_unitHaarOfAdditive_ringEquiv` and
  `map_pairingSelfDualMeasure_of_isometry`.

## The identity for nondegenerate self-dual measures

- `NondegenerateSelfDualSingularOrbitalIdentityAt h B γ`: the statement of
  `SelfDualSingularOrbitalIdentityAt h B γ` with the hypothesis
  `SelfDualCentralizerMeasures h ψ mx md` replaced by
  `NondegenerateSelfDualCentralizerMeasures h ψ mx md`. The other hypotheses (level-normalized
  Haar measures `mF`, `mU`, compatible quotient measures, integrability, centralizer models `IF`
  and `IU`) and the conclusion, with sign `(-1)^{r(IF) - r(IU)}` from the split ranks, are the
  same.
- `singularOrbitalIdentityAt_of_nondegenerateSelfDual`: at a semisimple `γ`,
  `NondegenerateSelfDualSingularOrbitalIdentityAt h B γ` implies `SingularOrbitalIdentityAt B γ`.
  Proof: `B_x` is nondegenerate because the upper coordinates of `x` are semisimple
  (`chartCentralizerTraceForm_nondegenerate`, `isSemisimple_chart_of_isStablyConjugate`). For
  centralizer measures normalized by one tangent volume,
  `exists_map_centralizerEquivs_eq_smul_selfDual` (module
  `KottwitzSplitCentralizerHaarComparison`) gives that `B'_δ` is nondegenerate and that the
  measures are one multiple of the self-dual unit measures for the standard character
  `baseFieldCharacter p`. Apply the hypothesis with this character.

## Reduction to exact norms

- `ExactNormSelfDualIdentityAt h B γ`: the statement of
  `NondegenerateSelfDualSingularOrbitalIdentityAt` for twisted representatives `δ` with `D.norm δ = D.extendPoints x`. Its hypotheses are the
  same, except the integrability hypotheses and the centralizer models, which it omits. Its sign
  is `(-1)^{len C_x - len C'_δ}`, where `len` is the length of an algebra as a module over itself
  (`Module.length`), for `C_x = chartCentralizerAlgebra c h x` and
  `C'_δ = twistedChartCentralizerAlgebra D h δ`.
- `nondegenerateSelfDualSingularOrbitalIdentityAt_of_exactNorm`: assume
  `SplitChartCentralizerLengthStatement`. At a semisimple `γ`, `ExactNormSelfDualIdentityAt h B γ`
  implies `NondegenerateSelfDualSingularOrbitalIdentityAt h B γ`.

Proof of the reduction. The length statement, with its two premises supplied by
`GroupScheme.semisimpleUnitsSplitRank` (module
`Langlands.GroupScheme.SemisimpleUnitsSplitRankProof`), turns the split ranks of the centralizer
models into the lengths of `C_x` and `C'_δ`. The conjugator `g = splitChartNormConjugator`
(`splitChartNormConjugator_spec`, module `KottwitzSplitChartNormNormalization`) gives
`D.norm (g⁻¹ δ τ(g)) = D.extendPoints x`. The twisted orbital integral is unchanged when the
centralizer and quotient measures are transported along `twistedCentralizerConj` and
`twistedQuotientConj` (`twistedOrbitalIntegral_twistedQuotientConj`). Compatibility is kept
(`isCompatible_twistedQuotientConj`), and so is the nondegenerate self-dual normalization
(`nondegenerateSelfDualCentralizerMeasures_twistedConj`). Finally `C'_δ` and `C'_{g⁻¹ δ τ(g)}` are isomorphic,
so they have the same length.

## Use

The module `KottwitzSplitChartSelfDualAssembly` proves `ExactNormSelfDualIdentityAt` from
the factor singular identity at the upper places and the fundamental lemma for the multiplier.
With this reduction and `singularOrbitalIdentityAt_of_nondegenerateSelfDual` it obtains the
singular orbital identity at the split charts. Normalizing
`δ` to an exact norm is the step of Arthur–Clozel, *Simple Algebras, Base Change, and the
Advanced Theory of the Trace Formula* (1989), Chapter 1, §3, where the norm of a twisted
representative is taken equal to the scalar extension of the base element.
