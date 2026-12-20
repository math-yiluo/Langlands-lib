# Trace data at the real places from the real Levi traces

The module `Langlands.Endoscopy.Tempered.RealLeviTraceData` (namespace
`Langlands.Endoscopy.Tempered.RealLeviTraces`) assembles the real-place results
of `Langlands.Endoscopy.Tempered.RealLeviTraces` into the interface
`WeakGlobalization.Signs.TraceData` of
`Langlands.Endoscopy.Tempered.WeakLeviTests`, and proves the two properties of
that interface used in the weak intertwining comparison (Arthur §6.4,
pp. 334–336; Mok §7.4 and Proposition 7.1.2): independence of the Levi traces
at every real place and the local expansion `Expands`.

## Setting

`P : V → Signs.RealPacket M` is a finite family (`Fintype V`) of real packets
over a presentation `M` of the component group, `e : X ↪ M.S` embeds the
component set `X` with the base point as origin, and
`D : ∀ v, RealLeviData (P v) X` gives at each real place the test algebra, the
Harish-Chandra modules, the outer orbits, the induced module with its
constituents, the normalized intertwining operators, the pairings and the signs.
`H : ∀ v, (D v).Hypotheses e` collects the hypotheses at each place; they are
described, with their sources, in the page of
`Langlands.Endoscopy.Tempered.RealLeviTraces`.

## Declarations

- `traceData D e H : Signs.TraceData P` has
  - `Y v := (D v).Tests`, the allowed tests at `v`: the elements `f` of the
    test algebra with `e f e = f` for the projector `e` to the chosen
    `K`-types and `θ f = f` for the outer automorphism `θ` (the identity
    outside the even orthogonal case);
  - `trace v m t := (D v).trace m t`, the Levi trace
    `∑_{π ↦ m} ⟨x₀, π⟩ tr π(f)`, the trace of `R_P(w_{x₀}) ∘ I_P(m, f)` with
    the sign `ε(m)` removed;
  - `scalar v m := (D v).scalar m`, the sign `ε(π_M)` at `π_M = m`;
  - `nonzero` from `RealLeviData.scalar_ne_zero`.
- `realExpansion D v b t := (D v).expansion b t`, the trace
  `tr (R_P(w_{x_b}) ∘ I_P(f))` of the normalized intertwining operator at the
  component `x_b = x₀ x_M` on the finite piece of the induced module, for an
  allowed test `t`.
- `traceData_linearIndependent D e H :
  ∀ v, LinearIndependent ℂ (((traceData D e H).tests e).trace v)`.
- `traceData_expands D e H : (traceData D e H).Expands e (realExpansion D)`,
  that is, for all `v`, `b`, `t`,
  `realExpansion D v b t = ∑ m, ε(m) * parityCharacter ((P v).label m ((P v).restrict (e b))) * trace v m t`.

## Proof

The trace of the Levi tests is the trace of the trace data by definition, so
`traceData_linearIndependent` at `v` is
`RealLeviData.linearIndependent_trace (H v)`. `traceData_expands` at `v`, `b`,
`t` is `RealLeviData.expansion_eq (H v) b t` applied to the underlying element
of the allowed test `t`. The mathematical content, the corner-ring
independence argument with averaging over outer orbits and the trace of the
intertwining operator through the real local relation on constituents, is in
`Langlands.Endoscopy.Tempered.RealLeviTraces`.

The module does not prove the hypotheses `H`, does not globalize, and does not
realize products of the real tests by global tests.
