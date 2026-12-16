# Isolating the prescribed outside lift in a fixed central sector

For the cover data and a cuspidal operator realization, `LiftsOutside` requires `IsKPFinitePlaceGlobalLift` at every finite place outside a finite set $V$. This implies lifting at cofinitely many places.

`HasOutsideWordTraces` requires `HasKPSectorWordTraces` for every choice of actual tame word operators on the outside factors of a reference product. The coefficient function $a$ is indexed by supported linear classes, and the factor $d$ multiplies each covered trace.

Suppose that the reference product realizes a trace-class cut operator $T$ and has left level-invariant factors outside $V$. Take a sector expansion $B$ with compatible central and coefficient characters. Under `HasTameTargetsOutside` and the word trace identities, `HasOutsideWordTraces.isolate` gives

$$
\sum_{X\in B}\mathbf{1}_{\mathrm{LiftsOutside}(X)}\,d\,\mathrm{kpDiscreteTraceWeight}(B,T,X)=a([S]).
$$

The conclusion is an unconditional sum in the sense of `HasSum`. The proof applies `HasTameTargetsOutside.selectors` to the reference factors, uses the rational projection identity of the adelic cover and the exponent of the roots of unity, and applies `HasKPSectorWordTraces.select` to the entire expansion. This keeps all auxiliary local types. If the right hand side is nonzero, `exists_lift_of_outside_sum` obtains a genuine discrete summand of nonzero weight in the prescribed sector that lifts everywhere outside $V$, since otherwise the sum would be zero. The word trace identities and nonvanishing are hypotheses.
