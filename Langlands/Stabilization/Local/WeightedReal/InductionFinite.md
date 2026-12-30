# Common ranges and spectral continuity for weighted traces

`InductionFiniteStatement` is a derived step for the real twisted trace of
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
volume 1, V.1.2, pp. 468–471. It addresses the compact-finite continuity
hypothesis of `WeightedDecayStatement` in the common induction picture of
`InductionEntireStatement`. Normalize the induction of a Hilbert representation
of the zero Levi of a parabolic pair. Use the Hilbert space at exponent zero
with the identifications `InducedTrace.identify` and any left Haar measure
on the group. Assume admissibility for the maximal compact subgroup `K` at zero.

For each smooth compactly supported test `f` with finite-dimensional left
`K`-translation span, write `I(ν,f)` for its integrated action at the complex
exponent `ν`. All ranges of `I(ν,f)` lie in one finite-dimensional subspace of
the `K`-finite vectors `F` at zero. This is simultaneous in all complex
exponents, with the subspace allowed to depend on `f`.

Let `a ↦ ν(a)` be a continuous exponent on any topological space. At `a` take
a bounded operator `B(a)` (the twisting operator in the application) and a
linear weight `W(a)` on a subspace containing `F`. Suppose that for each
`x` in `F`, the vector `B(a) W(a) x` depends continuously on `a`. Then
`W(a) I(ν(a),f) B(a)` defines a trace-class operator and its trace is a
continuous scalar function of `a`. The hypothesis concerns the product in
the cyclic order and permits varying weight domains.

The common range follows from the compact-coordinate argument of
`FiniteWeightedTraceProof`, indexing coordinates by the exponent as well as
the vector and using the fixed compact action. The finite compression identity
`operatorTrace_finite_compression` moves the weight to the right in the trace.
The resulting finite sum is continuous by operator norm continuity of `I(ν,f)`
and the assumed vector continuity. This statement does not assert continuity
of the weights arising from particular intertwining operators.
