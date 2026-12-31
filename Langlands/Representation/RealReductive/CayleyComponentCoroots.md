# Coroot families on the identity component

Let $P$ be a parabolic pair in a real reductive group $G$ of inner type,
let $H=G^\circ$, and let $\sigma$ be an irreducible discrete series of
the zero Levi. We first consider exponent zero.

`HasNoRealizedSingularReflection` at an algebra element $x$ says that on
each compact Cartan of $H$ containing $x$, no reflection in a root
vanishing at $x$ is induced by an element of $G$.
`HasComponentCorootFamilies` asks that each unitary discrete series
constituent of the coefficient on the component pair admit a full family
of the specified length $r$ satisfying `SupportsSeries` and this reflection
condition at its vector. The family may depend on the constituent.

## Counting summands

For $r=n+1$, `HasComponentCorootFamilies.limits` applies the connected
sum theorem of `CayleyConnectedFamily` to each such coefficient. All
$2^r$ limits share a parameter with trace-dual vector $x$. On a compact
Cartan the root values are purely imaginary, so a zero root pairing
implies vanishing at $x$. The reflection hypothesis thus gives
`IsFineComponentLimit` for every term.

`exists_fineInductionSum_of_componentCorootFamilies` deduces a fine
orthogonal sum of length $m$ on $G$ with
$$2^r\le m[G:H].$$
Indeed, the restricted coefficient has a finite discrete series
decomposition of positive length $k$, since its Hilbert space is nonzero.
Restriction of the induction then has $k2^r$ summands by
`ComponentInductionSum`. The construction in `CayleyComponentLimits`
gives the full sum. The restriction inequality in `OrthogonalSumIndexCount`
bounds $k2^r$ by $m[G:H]$, counting multiplicities throughout.

## Imaginary exponents

For a group satisfying `IsConnectedRealPoints`, start with a cuspidal
pair $S$, an irreducible discrete series coefficient, and an imaginary
exponent. Choose a pair $P$ with split part contained in that of $S$.
Suppose that for the inner induction in the zero Levi of $P$ the exponent
vanishes and the transported coefficient satisfies the component family
hypothesis of length $r=n+1$. Write $d$ for the commutant dimension of
the original induction and $e$ for the component index of that zero Levi.

`hasCayleyDecomposition_of_zeroLeviComponentCorootFamilies` gives the
Cayley decomposition if the Levi of $P$ is the full group or
$(d-1)e<2^r$, with subtraction in the natural numbers. Change the regular
element of $S$ to put that of $P$ in its closed chamber. This preserves
the commutant dimension. In the second case the count forces $d\le m$.
The induction in stages result of `CayleyRefinement` then lifts the fine
sum in either case. Returning to the original chamber and using the
equivalence with the singular coroot formulation gives the conclusion.
The family hypothesis and the bound for proper Levi subgroups are inputs.
