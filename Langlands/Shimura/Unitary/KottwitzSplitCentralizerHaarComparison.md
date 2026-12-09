# One scale for the ordinary and twisted centralizer measures of a split chart

Let `c : UnramifiedChart σ (rationalPrimePlace p) n` be an unramified chart at a prime `p` where
every place of `E` above `p` splits in `K` (`h : IsSplitAbovePrime E K p`). Let
`D : TestDatum c θ nfun j` be a test datum with unramified extension
`L = D.extension.field.Carrier` of `ℚ_p` and arithmetic Frobenius `φ`.

The modules `KottwitzSplitCentralizerChart` and `KottwitzSplitTwistedCentralizerChart` identify
the centralizer of `x ∈ G(ℚ_p)` with the unit group of an algebra `C_x`
(`chartCentralizerEquiv`), and the Frobenius twisted centralizer of `δ ∈ G(L)` with the unit
group of a `ℚ_p`-algebra `C'_δ` (`twistedChartCentralizerEquiv`). This module equips both
algebras with trace forms over `ℚ_p`. It then shows that two Haar measures normalized by one
tangent volume (`CentralizerTangentVolume`, in `KottwitzOrbitalCentralizer`) are the same multiple
of the unit Haar measures (`unitHaarOfAdditive`) of the self-dual measures of these forms.

## The trace form on `C_x`

- `chartBaseTraceForm E K n p` is the symmetric `ℚ_p`-bilinear form
  `((q, t), (q', t')) ↦ ∑_{w upper} Tr_{K_w/ℚ_p}(tr(q_w q'_w)) + t t'` on
  `Π_{w upper} M_n(K_w) × ℚ_p` (`chartBaseTraceForm_apply`, `chartBaseTraceForm_isSymm`).
- `chartCentralizerTraceForm c h x` is its restriction to `C_x`
  (`chartCentralizerTraceForm_isSymm`).
- `chartCentralizerTraceForm_basis`: on the basis `chartCentralizerBasis` of `C_x` defined by a
  tangent basis `b` of the centralizer, the form takes the values
  `chartTangentBilinForm ℚ_p c h (b i) (b j)` (in `KottwitzSplitTracePairing`). This follows
  from `chartTracePairing_baseField`.
- `chartCentralizerTraceForm_nondegenerate`: if the matrix coordinates `π(x)_w` of `x` at the
  upper places are semisimple (`IsSemisimpleMatrix`), the trace form on `C_x` is
  nondegenerate. An element `(q, t)` of `C_x` has `q_w` commuting with `π(x)_w` for every `w`,
  and `C_x` contains every `(y, s)` with this property. Pairing with `(Pi.single w (a • Y), 0)`
  for `a ∈ K_w` and `Y` commuting with `π(x)_w` gives `Tr_{K_w/ℚ_p}(a · tr(q_w Y)) = 0`. Since
  `K_w/ℚ_p` is separable, `tr(q_w Y) = 0` (`traceForm_nondegenerate`), and then `q_w = 0` by
  `eq_zero_of_trace_mul_eq_zero` (in `SemisimpleCommutantTrace`). Pairing with `(0, 1)` gives
  `t = 0`.

## The trace form on `C'_δ`

Here `L ⊗[ℚ] A` and `C'_δ` are as in `KottwitzSplitTwistedCentralizerChart`, and `L` acts on
`K_w ⊗[ℚ_p] L` through the right factor.

- `upperMatricesMap_frobenius`: coefficient change along `φ` is the entrywise Frobenius
  `chartFrobeniusMatrices D`.
- `chartTracePairing_twisted_fixed`: on `C'_δ` the `L`-valued pairing `chartTracePairing` is fixed
  by `φ`. An element `(q, t)` of `C'_δ` satisfies `Φ(q) = δ̂⁻¹ q δ̂` and `φ(t) = t`, where `δ̂` is
  the projected chart value of `δ`. The pairing is functorial (`chartTracePairing_map`) and
  invariant under conjugation (`chartTracePairing_conj_mk`).
- `exists_algebraMap_eq_chartTracePairing`: hence its values lie in `ℚ_p`. This uses the
  fixed-field clause of `D.isCyclicAlgebra_extensionFrobeniusEquiv`.
- `twistedTraceValue` is the resulting `ℚ_p`-value (`algebraMap_twistedTraceValue`). It is
  additive and `ℚ_p`-linear in the first argument and symmetric, by injectivity of
  `ℚ_p → L` and `chartTracePairing_smul_left`, `chartTracePairing_add_left`,
  `chartTracePairing_comm`.
- `twistedChartCentralizerTraceForm D h δ` is the symmetric `ℚ_p`-bilinear form on `C'_δ`
  (`twistedChartCentralizerTraceForm_isSymm`).
- `algebraMap_twistedChartCentralizerTraceForm_basis`: on `twistedChartCentralizerBasis`, its
  values map to `chartTangentBilinForm L c h (b i) (b j)` in `L`.

## Equal Gram determinants and one scale

- `det_toMatrix_centralizerTraceForms_eq`: let `bx` and `bδ` be tangent bases of the two
  centralizers whose `chartTangentBilinForm` Gram determinants agree in `ℚ̄_p`, after
  `baseEmbedding` and `extensionAlgHom D` respectively. Then the Gram determinants of the two
  trace forms in the bases `chartCentralizerBasis` and `twistedChartCentralizerBasis` agree in
  `ℚ_p`. The proof applies `RingHom.map_det`, the fact that `extensionAlgHom D` is a
  `ℚ_p`-algebra map, and injectivity of `baseEmbedding`.
- `exists_map_centralizerEquivs_eq_smul_selfDual`: let `V` be a tangent volume, `mx` a Haar
  measure on the centralizer of `x` with `V.AssociatedOrdinaryHaar x mx`, and `md` a Haar measure
  on the twisted centralizer of `δ` with `V.AssociatedTwistedHaar D δ md`. Let `ψ` be a
  nontrivial unitary additive character of `ℚ_p`, and assume that the trace form on `C_x` is
  nondegenerate. Then the trace form on `C'_δ` is nondegenerate, and there is `l` with

  `mx.map (chartCentralizerEquiv c h x) = l • unitHaarOfAdditive C_x (pairingSelfDualMeasure ψ B_x)`,

  `md.map (twistedChartCentralizerEquiv D h δ) = l • unitHaarOfAdditive C'_δ (pairingSelfDualMeasure ψ B'_δ)`,

  where `B_x` and `B'_δ` are the two trace forms.

  Proof: `exists_tangentBases_gram_eq` gives tangent bases `bx` and `bδ` with Cayley-box
  volumes `V.scale · p^{-m·dim}` at high levels and equal Gram determinants in `ℚ̄_p`. The
  previous result turns this into equal Gram determinants in `ℚ_p`, so `B'_δ` is nondegenerate
  (`LinearMap.BilinForm.nondegenerate_iff_det_ne_zero`). Let `e : C_x ≃ C'_δ` send the basis
  of `C_x` to the basis of `C'_δ`. Then `map_selfDualMeasure_pairing_of_det_eq` (in
  `SelfDualPairingTransport`) shows that `e` carries the self-dual measure of `B_x` to that of
  `B'_δ`, so the two self-dual measures give equal volumes to corresponding coordinate boxes.
  At a level `m` beyond all thresholds, `exists_map_chartCentralizerEquiv_eq_smul` and
  `exists_map_twistedChartCentralizerEquiv_eq_smul` express both measures with the scalar
  `V.scale · p^{-m·dim} / μ(X_m)`, which is the same on both sides.

The trace forms are used over `ℚ_p` through `Global.FiniteCompletion.valuativeRel` and
`Global.FiniteCompletion.isNonarchimedeanLocalField` at the place `rationalPrimePlace p`.

## Origin

Normalizing Haar measures on centralizers by self-dual measures of the trace form, and comparing
the centralizer of a norm with the twisted centralizer through an inner twist, is the standard
measure convention in the comparison of orbital and twisted orbital integrals for base change
(Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*
(1989), Chapter 1). The module derives the comparison from the Library's tangent-volume
normalization: the determinant-one transport data of `CentralizerTangentVolume` force equal Gram
determinants, and equal Gram determinants give equal self-dual measures. This yields a single
scalar `l` for the ordinary and twisted measures, as needed for the singular orbital identity at
the split unramified charts.
