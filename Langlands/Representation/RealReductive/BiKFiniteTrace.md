# Integrated operators of compactly supported functions; traces of bi-`K`-finite functions

Module: `Langlands.Representation.RealReductive.BiKFiniteTrace`, namespace
`Langlands.RealReductive`.

This internal module supplies two facts about the integrated operators
`π(f) x = ∫_H f(h) π(h) x dμ(h)` of `HasIntegratedOperator` and `HasTraceOn`
(`IntegratedOperator`), for a jointly continuous representation `π` of a topological group
`G` on a Hilbert space.

1. If `f` is continuous with compact support on the subgroup `H` and `μ` is finite on compact
   sets, the integrals define a bounded operator. The integrated operator and its trace are
   unique when they exist.
2. Let `π` be admissible for a subgroup `K` (`IsAdmissibleLC`). Let `μ` be a left invariant
   measure on `G`, taken as the subgroup `⊤`. If `f` is continuous with compact support and
   its left `K`-translates span a finite-dimensional space, then `π(f)` has finite rank, so it
   is trace class. In particular every bi-`K`-finite test function of a real reductive group
   (`biKFiniteTestFunctions`, with `K = R.maximalCompact`) acts by a trace-class operator on
   every Hilbert representation admissible for `K`.

The second fact is the usual reason why `K`-finite functions have trace-class operators on
admissible representations: `π(f)` maps into finitely many `K`-isotypic components, each
finite-dimensional. The proof below uses only the finite-dimensionality of the intertwiner
spaces in the definition of `IsAdmissibleLC`.

## Main results

- `HasIntegratedOperator.eq`, `HasTraceOn.eq`: the integrated operator is determined by its
  integrals, so the trace in `HasTraceOn π H μ f c` is unique.
- `isTraceClass_of_finiteDimensional_range T hT`: a bounded operator of finite rank on a
  Hilbert space is trace class.
- `integrable_smul_action π hπ H μ hf hfc x` and
  `exists_hasIntegratedOperator π hπ H μ hf hfc`: for `f` continuous with compact support on
  `H` and `μ` finite on compact sets, each `h ↦ f(h) π(h) x` is integrable, and there is a
  bounded operator `T` with `HasIntegratedOperator π H μ f T`.
- `continuous_hasCompactSupport_top hf hfc`: a function continuous with compact support on
  `G` is so on the subgroup `⊤`.
- `continuousCompactSupport`: the continuous functions with compact support, as a complex
  subspace of `G → ℂ`.
- `leftTranslateSpan K f`: the span of the left translates `g ↦ f(k⁻¹ g)`, `k ∈ K`;
  `leftTranslateRep K f` is the representation of `K` on it by left translation.
- `span_range_eval_eq_top E`: on a finite-dimensional space `E` of functions on a set `X`, the
  evaluations at the points of `X` span the dual space.
- `continuous_leftTranslateRep K hf hfc hfin φ ℓ`: for `f` continuous with compact support
  and `leftTranslateSpan K f` finite-dimensional, every linear functional `ℓ` gives a
  continuous function `k ↦ ℓ(k · φ)`.
- `exists_hasTraceOn_of_leftTranslateSpan_fg V K hadm μ hf hfc hfin`: for `V` admissible for
  `K`, `μ` left invariant and finite on compact sets, and `f` as above,
  `∃ c, HasTraceOn V.action ⊤ μ f c`.
- `continuous_hasCompactSupport_of_mem_smoothTestFunctions R hf`: a test function of
  `smoothTestFunctions` is continuous with compact support.
- `leftTranslateSpan_fg_of_mem_biKFiniteTestFunctions R hf`: the left
  `R.maximalCompact`-translates of a bi-`K`-finite test function span a finite-dimensional
  space.
- `exists_hasTraceOn_of_mem_biKFiniteTestFunctions R V hadm μ hf`: for
  `f ∈ R.biKFiniteTestFunctions`, `V` admissible for `R.maximalCompact` and `μ` a Haar measure
  on `⊤`, `∃ c, HasTraceOn V.action ⊤ μ f c`.

## Proofs

**Bounded integrated operator.** This is the argument of `integratedOperator`
(`IntegratedOperator`) for a general subgroup and function. The integrand is continuous with
compact support, so it is integrable, and the integral is linear in `x`. On the compact
support `s` of `f`, each orbit `h ↦ π(h) x` is bounded. By the Banach–Steinhaus theorem the
operators `π(h)`, `h ∈ s`, have a common bound `C`. Then
`‖∫ f(h) π(h) x dμ‖ ≤ (∫ |f| dμ) · C · ‖x‖`.

**Finite rank.** Write `E = leftTranslateSpan K f`, finite-dimensional, with `K` acting by left
translation. Each element of `E` is continuous with compact support. Define
`e : E → (V → V)` by `e(φ)(x) = ∫ φ(g) π(g) x dμ(g)`. Left invariance of `μ` gives
`e(k · φ)(x) = π(k) e(φ)(x)`: substitute `g ↦ k g` and move the bounded operator `π(k)` out of
the integral. The functionals `k ↦ ℓ(k · φ)` are continuous, since `ℓ` is a finite linear
combination of evaluations (`span_range_eval_eq_top`, proved with
`Subspace.dualCoannihilator_dualAnnihilator_eq`). Admissibility of `V` makes
`IsAdmissibleLC V.action K` the admissibility `IsAdmissibleGKModule` of the restriction of
`V` to `K`. So `finiteDimensional_span_range_of_compactCoordinates`
(`Archimedean.AdmissibleProductTensor`) shows that the vectors `e(f)(x)`, `x ∈ V`, span a
finite-dimensional space. These vectors form the range of `π(f)`, which is therefore
finite-dimensional. So `π(f)` is trace class: it factors through its range, and
`operatorTrace_finite_compression` (`Analysis.OperatorTraceFiniteCompression`) applies.

**Bi-`K`-finite test functions.** A test function is smooth, hence continuous, with compact
support. Bi-`K`-finiteness puts all `g ↦ f(k₁ g k₂)` in a finitely generated subspace `W`.
The left translates `g ↦ f(k⁻¹ g)` are the case `(k₁, k₂) = (k⁻¹, 1)`, so their span lies in `W`
and is finite-dimensional. A Haar measure is left invariant and finite on compact sets.
