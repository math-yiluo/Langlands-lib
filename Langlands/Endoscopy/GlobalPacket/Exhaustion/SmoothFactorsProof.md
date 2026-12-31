# Smooth and Hilbert realizations at finite places

The theorem `smoothFactors` proves `SmoothFactorsStatement`. Choose an
invariant positive definite form and its Hilbert completion from
`Langlands.Representation.Unitary.Completion`. The completion map $j$ is
injective, equivariant and has dense range. Smoothness on the original
space gives continuity of all completed orbits. Choose a generator of
the smooth $K$-fixed space if it has dimension one, and any nonzero
vector otherwise. Normalize its image to obtain the unit vector.

For each open subgroup, `IsotypicTrace.exists_fixed_preimage_of_mem_closure`
recovers a smooth fixed preimage of every Hilbert fixed vector. Equivariance
gives the converse. Thus the fixed space is finite-dimensional, and when
the prescribed space is a line its normalized generator spans it.

For a Schwartz–Bruhat test $f$, `IsotypicTrace.map_integratedAction`
identifies the two integrated actions on $j(V)$. Let $S$ be the range
of the smooth operator. Admissibility makes $S$ finite-dimensional, so
$j(S)$ is closed. By continuity and density the whole Hilbert operator
has image in $j(S)$. It factors through this finite-dimensional Hilbert
space and is trace class. `IsotypicTrace.operatorTrace_eq_trace_of_range`
computes its trace on $S$ by the smooth operator restricted there.
`Character.distribution_eq_subspace` computes the smooth character by
exactly the same trace.
