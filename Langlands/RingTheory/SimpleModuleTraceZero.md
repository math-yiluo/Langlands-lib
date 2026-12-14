# Matrix tests from simple modules

The module gives two elementary algebraic reductions for level Hecke algebras. The tested modules have underlying types in `Type`, with compatible actions of the algebra and the scalar field.

`SimpleModuleTraceZero k a` means that the action of $a$ on every finite-dimensional simple module has trace zero. The same holds on every finite-dimensional module, since finite dimension implies finite length over the algebra. The proof inducts on finite length and applies additivity of trace for the underlying invariant vector subspace and quotient, in the form `LocalFactor.BrauerKernel.trace_eq_trace_restrict_add_trace_mapQ`. For a field in `Type`, pulling back the column vector action along a matrix representation then gives `SimpleModuleTraceZero.matrix_trace` for any matrix size.

`SimpleModuleRankBound k A d` requires a common bound $d$ on the dimensions of simple modules of an algebra in `Type`. If every matrix representation of size at most $d$ kills an element, it lies in the Jacobson radical. Indeed for any maximal left ideal the simple quotient module admits a basis of size at most $d$. Testing the matrix of the action and applying it to the class of one puts the element in that ideal. Intersecting the maximal left ideals gives the claim.
