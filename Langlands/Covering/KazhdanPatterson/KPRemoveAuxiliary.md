# Removing auxiliary factors from a summable comparison

`KPTracePlace.removeAuxiliary` proves `RemoveAuxiliaryStatement`. Consider
finite families of varying places $P_v$ and auxiliary places $Q_u$, all
with the same rank, degree and twist parameter. Fix an `IntegralPair`
$y_u$ at each auxiliary place. At each varying place allow a `TwistedModel`
of the linear representation by a smooth unitary determinant character
trivial on the $n$th roots of unity.

Suppose `AuxiliaryComparison` holds. For all matching pairs $x_v$ at the
varying places, this says that the product of the normalized auxiliary
linear traces and the normalized twisted linear traces at $x_v$ is a
summable sum of products of covering traces at all the places, with fixed
natural multiplicities $M_i$. Then `Comparison` holds at the varying places
for some family of covering constituents and the original linear models.

## Proof

Write $C$ for the product of the normalized linear traces at the auxiliary
places. It is nonzero. If the ratio of covering to normalized linear trace
at $u$ in term $i$ is $t_{iu}$, the auxiliary contribution including the
multiplicity is $C k_i$ with $k_i=M_i\prod_u t_{iu}$ a natural number.
Multiply the summable identity by $C^{-1}$ and use `kpTrace_hasSum_copies`
to replace each index $i$ by $k_i$ copies. The new indexing type is
independent of the varying tests. Applying `untwistComparison` removes
the determinant twists while retaining this index type. This argument
derives the elimination step from the trace ratios and the normalized
product identity without any finiteness assumption on the initial spectrum.
