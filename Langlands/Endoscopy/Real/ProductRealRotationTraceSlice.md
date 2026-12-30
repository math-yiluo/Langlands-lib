# A common test for normalizing a family of lifts

Fix a finite set of oriented classes, a Haar measure on the norm-one slice, connected real points, a compact Cartan and a continuous action of the negative component. Assume that each oriented representative admits a unitary lift. Write $T_X$ for the negative component trace of one such lift and $A_{X,x}$ for the [ordinary trace average](ProductRealRotationTraceAverage.md) at a nonzero vector $x$ of the representative.

`IsTraceSlice` asks whether a proposed family $b_X$ on the smooth tests admits a single test $k$ such that, for every class $X$,

$$
b_X(k)=1,\qquad A_{X,x}(k,f)=b_X(f)
$$

for every test $f$ and every nonzero $x$ in the space of $X$. The condition uses only ordinary operators and has no lift argument.

`isTraceSlice_iff` proves equivalence with the product identities $T_X(f)T_X(g)=b_X(f)b_X(g)$. Indeed, irreducibility supplies a nonzero $x$. The average is $T_X(k)T_X(f)$ and evaluation at $k$ gives $T_X(k)^2=1$. Multiplying two of the slice equations gives the product identity. Conversely, the [product criterion](ProductRealRotationTraceNormalization.md) provides lifts whose traces are the proposed functions. [Interpolation](ProductRealRotationTraceIndependence.md) on the entire finite set gives a common test with value one for all these traces. Evaluating the product identities with this test recovers the slice equations.

`existsUnique_traceRows_iff` thus identifies this condition with existence of a unique family of lifts having the prescribed negative component traces. Uniqueness holds on the fixed representation spaces by applying the one-class result at each index. For proposed functions given by integrals, `existsUnique_traceIntegrals_iff` separates absolute convergence of every density from the slice equations for the resulting integrals. The densities may depend on the test with no linearity assumption.
