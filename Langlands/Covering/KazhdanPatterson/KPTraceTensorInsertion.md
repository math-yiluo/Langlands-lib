# Insertion in one tensor factor

`kpTraceInsertAt ν i j b u` replaces the factor at $i$ by the integral of
$u_i(j(x)^{-1}g)$ against $b(x)\,d\nu(x)$ and preserves every other factor.
This is the coordinate form of `kpTraceInsert` from `KPTraceLocalInsertion`.

`kpTraceInsertAt.linear` and `kpTraceInsertAt.tensor` identify the new tensor
with the corresponding integral of translates on the ordinary group and on
the cover. The ordinary formula uses `linearTensor_apply` with a restricted
product isomorphism. For the cover, `kpTraceInsertAt.genuine` first verifies
that centrality allows the common character to pass through the integral and
that changing one factor preserves the cofinite level condition. This permits
use of `IsGenuineLocalFactors.restrictedTensor_coverMap` for both tensors.

Both formulas follow by lifting a group element through the surjection from
the restricted product. The cofinite level condition makes each product
finite away from factors equal to one. Separating the singleton $\{i\}$
leaves a product that is constant in the integration variable. Pulling it
out of the integral requires no nonvanishing or integrability hypothesis.
