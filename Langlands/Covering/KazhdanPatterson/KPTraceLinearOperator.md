# Linear trace after insertion of spherical letters

`kpTraceLinearOperator` asks for a trace class operator on the full canonical automorphic space given by integration of `kpTraceLinearAction` against a scalar function, with image contained in the cuspidal space. The Haar measure is transported from the norm one adelic group scheme by `normOneAdelicHomeomorph`.

For a split and centrally averaged restricted tensor admitting such an operator, `kpTraceLinearInsert.trace` establishes `kpTraceOperatorTrace` for the tensor with a word of standard spherical tests inserted. The value is `kpTraceLinearWordTrace` with constant selector, so all cuspidal summands contribute.

The ambient word preserves the cuspidal space. Indeed each letter integrates translates, which lie in the cuspidal subrepresentation, and the space is closed. Thus the product of the ambient word and the initial operator still has cuspidal image, and it is trace class by the ideal property. Cyclicity twice identifies the trace of the compression with the trace on the full space, since projection onto the cuspidal image space fixes the output. `kpTraceLinearWordTrace.const` evaluates this compressed trace. Finally `kpTraceLinearInsert.integral` identifies the product with the inserted integral, and `kpTraceLinearUnitary.trace` carries it to the matrix quotient.
