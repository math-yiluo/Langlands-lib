# Proof of interpolation through standard characters

`standardTraceInterpolation` proves the [interpolation criterion](StandardTraceInterpolation.md) for the local step in Arthur §3.5, pp. 154–156 and 163–164, (3.5.3)–(3.5.6) and (3.5.12), and Mok §4.3, pp. 99–100, (4.3.31).

For each test, take a finite-dimensional subspace of the embedded core containing the image of the whole Hilbert space. Injectivity and intertwining show that the algebraic test operator has range in that subspace as well. `operatorTrace_eq_trace_of_range` and `FiniteRankEnd.trace_eq_subspace` identify both traces with the trace on this same subspace.

The tests acting by zero on a particular core form a proper complex subspace. A finite union of such subspaces cannot cover the test space. Choose a single test $f$ acting nontrivially on every core. Apply `FiniteRankSeparationStatement` to its finite-rank operators to obtain an element $a$ of the algebra giving prescribed translated traces. The left ideal condition realizes $a\operatorname{incl}(f)$ by one ordinary test, and multiplication in the algebra is composition on all cores. The trace identity just proved therefore gives simultaneous interpolation of the irreducible traces.

To prescribe the standard characters, remove a row whose head has maximal weight and solve the remaining finite system by induction. Change the value at that head by the error in the removed row. Its diagonal multiplicity is one. Every other row has a distinct head of at most the chosen weight, so strict lowering forces its multiplicity at the changed position to be zero. The irreducible interpolation result realizes this solution.

Finally prescribe each selected lift the value attached to its orbit. In each block the first assertion of `LocalTraceInterpolationStatement` solves the finite central-cover character transform with the inverse lifts. Interpolate the resulting standard character values and average the test. Every row in the sum for a given lifted character has the same prescribed value. The normalization by the size of the nonempty indexing set cancels the repetition.
