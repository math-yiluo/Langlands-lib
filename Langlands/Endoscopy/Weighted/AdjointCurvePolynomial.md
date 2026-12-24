# Scalar evaluation of operator polynomials

The coefficient ring $R$ may be the endomorphism ring of a Lie algebra over a field $k$.
Scalar evaluation `ev` is a ring homomorphism since the scalars are central.
`transform` applies a linear map coefficient by coefficient. It commutes with
scalar evaluation. For infinite $k$, applying all linear forms reduces equality
of two operator polynomials to scalar polynomial identity (`ev_ext`).

`stretch D n N` sums $D_i T^{(n+1)i}$ over $0\le i<N$. If $D_N=0$ and
$D_1D_i=(i+1)D_{i+1}$, reindexing the derivative gives
$(n+1)D_1 T^n$ times the same polynomial. These are the identities
needed for the divided powers of an additive root subgroup.

For $A'=bA$ with $A$ of degree less than $p=\operatorname{char} k$,
coefficient comparison and division by the indices $1,\dots,p-1$ give
$A_i=b^i A_0/i!$. Summation gives `ev_solution`. If $A_0=1$,
replace $T$ by $T+a$ using centrality again. The product rule shows
that this substitution commutes with the derivative by induction on the
polynomial. It does not increase degree. Applying the same formula to the
translated polynomial with initial value $A(a)$ yields
$A(t+a)=A(t)A(a)$ in `ev_add_solution`.

These are elementary polynomial identities for constructing additive curves
with prescribed adjoint action in `AssociatedExponential`.
