# Root sums at chambers and walls

For a Vogan Cartan `C`, `C.rootSum S` is the sum of the adjoint weight spaces indexed by `S`, allowing the zero weight whose space is the complex Cartan. The spaces are independent by restriction to the real Cartan. In particular disjoint index sets give disjoint sums. By the Lie algebra derivation rule, a bracket of weight vectors has weight the sum of their weights. `rootSum_lie` extends this to the two sums by taking inverse images of the target subspace under the two adjoint maps.

`C.Cut B N` says that a real linear functional on the weight space selects `B` by nonnegativity among roots and zero, and `N` by strict positivity among roots. Thus `C.rootSum B` is a Lie subalgebra and `C.rootSum N` is contained in it and stable under its action.

`chamberCut` applies this construction to a positive system with zero adjoined. Given a wall at $\alpha$ in a chamber $S$, `wallCut` uses the wall functional. Its nonnegative weights are $S$ with $0$ and $-\alpha$ adjoined, and its positive weights are $S$ with $\alpha$ removed. Indeed, any root outside $S$ has its negative in $S$, and this negative has strictly positive value unless it equals $\alpha$.

These internal Lie algebra constructions describe the common positive root spaces for a change of polarization.
