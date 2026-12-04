# Compressions to subspaces of a closed subspace

The module `Langlands.Analysis.CompressionSubspace` (namespace
`Langlands.Analysis.OperatorIdeals`) compares two compressions. Let `E` be a complex inner product
space, `D` and `P ≤ D` subspaces with orthogonal projections, `B` a bounded operator on `E`, and
`B_D = P_D ∘ B ∘ ι_D` the compression of `B` to `D` (the form of the Library's
`Langlands.TraceFormula.canonicalDiscreteIntegratedAction`, the compression of the integrated
right action to the discrete spectrum). The compression of `B_D` to `P`, viewed inside `D` as
`Submodule.comap D.subtype P`, is the compression of `B` to `P` transported by the canonical
isometric equivalence.

## Declarations

- `comapSubtypeEquiv D P hPD : P ≃ₗᵢ[ℂ] Submodule.comap D.subtype P` for `hPD : P ≤ D`, the
  identity on elements.
- `orthogonalProjectionOnto_comap_comp`: for `y ∈ E`, the projection onto
  `Submodule.comap D.subtype P` (inside `D`) of the projection of `y` onto `D` is, in `E`, the
  projection of `y` onto `P`.
- `compression_comap_eq_isometryConj`: the compression of `B_D` to `Submodule.comap D.subtype P`
  equals `isometryConj (comapSubtypeEquiv D P hPD)` applied to the compression of `B` to `P`
  (`Langlands.Analysis.OperatorTraceIsometry`).
- `compression_comap_traceClass`: if the compression of `B` to `P` is trace class, then so is the
  compression of `B_D` to `Submodule.comap D.subtype P`, with the same trace
  (`isTraceClass_isometryConj`, `operatorTrace_isometryConj`).
- `compression_traceClass_of_comap` applies conjugation along the inverse isometry to transfer
  trace class and trace equality from the compression inside `D` to the compression in `E`.
- `hilbertSum_trace_hasSum_comap`: for a Hilbert sum decomposition of the complete space `D`
  by complete subspaces `P i ≤ D`, a trace-class compression `B_D` yields trace-class ambient
  compressions to every `P i`. The traces of those compressions sum to the trace of `B_D`.
  The proof applies `hilbertSum_trace_hasSum` to the corresponding subspaces inside `D` and
  replaces the individual traces using `compression_traceClass_of_comap`.

## Proof of the projection identity

Put `z = P_P y ∈ P ⊆ D`. By `Submodule.eq_starProjection_of_mem_orthogonal` in `D`, it suffices
that `P_D y − z` is orthogonal in `D` to every `w ∈ P`. In `E`,
`P_D y − z = (y − z) − (y − P_D y)`, and both terms are orthogonal to `w`: the first because
`y − P_P y ∈ Pᗮ`, the second because `w ∈ D` and `y − P_D y ∈ Dᗮ`.
