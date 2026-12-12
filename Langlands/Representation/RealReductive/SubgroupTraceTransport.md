# Transport of integrated operators and traces between equal subgroups

Module: `Langlands.Representation.RealReductive.SubgroupTraceTransport`, namespace
`Langlands.RealReductive`.

Integrated operators (`HasIntegratedOperator`) and traces (`HasTraceOn`, module
`IntegratedOperator`) are taken over a subgroup `H` of `G` with a measure on `H`. Two subgroups
that are equal as subgroups, for example `R.zeroGroup` and `⊤` when `R.zeroGroup = ⊤`, are
different types, and a statement over one does not apply to the other as it stands. This module
moves integrated operators and traces along an isomorphism of topological groups that is
compatible with the inclusions into `G`. It also records the trace of the zero function and
the dependence of a trace over `H` on the values of the function on `H` only.

## Declarations

- `hasIntegratedOperator_zero`, `hasTraceOn_zero`: the zero function on `H` has the integrated
  operator `0`, which is trace class with trace `0`.

- `Subgroup.continuousMulEquivOfEq h : H ≃ₜ* H'` for `h : H = H'`: the identity between equal
  subgroups, as an isomorphism of topological groups (`MulEquiv.subgroupCongr` with continuity of
  both directions). `Subgroup.coe_continuousMulEquivOfEq_apply` says it is the identity on
  elements of `G`.
- `HasIntegratedOperator.map_equiv e he`: for `e : H ≃ₜ* H'` with `(e x : G) = x` for all `x`
  (`he`), an integrated operator over `H` for `μ` is an integrated operator over `H'` for the
  image measure `e_* μ` (`μ.map e`).
- `HasTraceOn.map_equiv e he`: the same for traces.
- `HasTraceOn.of_map_equiv e he`: the converse, a trace over `H'` for `e_* μ` is a trace over `H`
  for `μ`.
- `HasTraceOn.congr_subgroup hff hc`: a trace `c` of `f` over `H` is a trace of every `f'`
  with `f(h) = f'(h)` for all `h ∈ H` (`hff`), since the integrated operator only involves the
  values on `H`.

The image of a Haar measure under `e` is again a Haar measure (Mathlib's instance
`ContinuousMulEquiv.isHaarMeasure_map`), so Haar-measure hypotheses transfer as well.

## Proof

For the zero function every integrand `h ↦ 0 • π(h) x` is `0`, integrable with integral `0`;
the zero operator is trace class with trace `0` (`isTraceClass_zero`, `operatorTrace_zero`).
For `congr_subgroup` the integrands of `f` and `f'` over `H` agree pointwise.

`e` is a homeomorphism, hence a measurable equivalence `e'`, and `μ.map e = μ.map e'`.
Integrability and integrals over `H'` for `μ.map e'` are those over `H` of the composite with
`e'` (`integrable_map_equiv`, `integral_map_equiv`). Since `e` is the identity on elements of `G`,
the composite of `h ↦ f(h) π(h) x` with `e` is the same function on `H`. For the converse, apply
`map_equiv` to `e.symm` and use `(μ.map e).map e.symm = μ` (`Measure.map_map`, `Measure.map_id`).
